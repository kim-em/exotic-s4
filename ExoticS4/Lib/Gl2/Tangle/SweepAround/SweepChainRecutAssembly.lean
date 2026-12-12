/-
Unified sweep-around chain-level recut assembly (Paper F §4; MWW §3, Theorem 1.1 & 3.3,
Lemmas 3.8–3.12, Proposition 3.13, Corollary 3.14; BHPW §2.5; OBS.sign / OBS.sign2).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Basic
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ClosedSweep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomSweep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomBigon
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomCancel
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3ChainEquations
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientCertificate
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedComparison
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedR3
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.OrientationDictionary
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Agreement
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R1Clips
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DotTransport

/-!
# Sweep-Around Chain-Level Recut Assembly

Pure-library assembly unifying the fifteen chain-level sweep-around leaf modules
(`OBS.sign` / `OBS.sign2`, Paper F §4, Morrison–Walker–Wedrich §3, BHPW §2.5):

1. **Transfer-Pair Identity Law & Closed Braid Bottom-Sweep Cancellation Package**
   (`Basic`, `ClosedSweep`, `BottomSweep`, `BottomBigon`, `BottomCancel`, `BottomSign`,
   `BottomMatch`):
   - Conjugacy transport and `Cx.HEquiv` stability of `TransferPair.IdentityLaw`.
   - Exact exterior-weight degree balance (`frontDeg + backDeg = 0`), turnback-list preservation
     across `closingMatch`, and `ClosedBraidSweepPackage` for closed braid words `β`.
   - Exact 3-cycle and flip-inversion laws for `bigonGlue`, cut-disjointness for `bigonCuts`,
     involutivity of `orientedSign`, `pairSign`, and `restSign`, bilateral transpose relations for
     `bottomCancel` and `bottomSweep`, matched bigon-sign coincidence on support, and
     `BottomSweepCancellationPackage`.

2. **Filtered RIII Chain Equations & Twelve-Coefficient Placed Comparison Package**
   (`R3ChainEquations`, `R3CoefficientCertificate`, `PlacedComparison`, `PlacedR3`):
   - Ring-homomorphism compatibility `map_phase_eq_sweepExternalPhase`, involutivity of `phase`
     and `sweepExternalPhase`, commutator characterization of `chainEquation = 0`, bilateral
     entry comparisons (`coefficient_back_eq_phase_mul_front`,
     `matchingEntry_back_eq_phase_mul_front`), and RII endpoint-sign factorization
     `matchingEntry_eq_riiSign_mul`.
   - Functorial laws for `Diagram.Match.pullback` (`pullback_zero`, `pullback_add`,
     `pullback_zsmul`, `pullback_id`, `pullback_eq_zero_iff`), groupoid index composition for
     `signedWordMatch`, inverted placed entry comparison, consecutive `FilteredComparison`
     composition, and `PlacedR3ChainCertificate` (with concrete `uprightMaps` instantiation).

3. **Orientation Dictionary, RII Weight Agreement & RI End-Clip Degree-Zero Package**
   (`OrientationDictionary`, `R2Agreement`, `R1Clips`):
   - Monoid action of `PlaneChange` (`id`, `comp`, `det_comp`, `map_comp`) on `PlanarNormalChart`
     (showing double reflection preserves convention and reverse-then-reflect preserves convention),
     exact parity classification of `phase_sphere`, composite subdivision-relabel marked-dot
     squares, and `OrientationDictionaryPackage`.
   - Algebraic calculus for `SweepAgreement` (`refl`, `ofSign_congr`, `comp_ofSign`, equal-grade
     entry formula, and unit-sign cancellation) in `R2WeightAgreementPackage`.
   - Four-case classification of `IsR1`, composite filtered sandwich projection
     `r1_sandwich_gradePart_comp`, exact front/back sandwich equality for `FilteredComparison` and
     `SweepAgreement`, and `R1EndClipPackage`.

4. **Sweep Dot-Transport & Saddle/Cup Commutation Package**
   (`DotTransport`, `OrientationDictionary`, `R1Clips`, `PlacedComparison`, `BottomCancel`):
   - Commutativity of shaded dot matrices, polynomial/power saddle-slide laws
     `(dotMat b ^ n - dotMat a ^ n) ⬝ saddleMat a b = 0`, convention-independent saddle kernel,
     bilateral R1 decorated cup/cap kernel & normalization, and unified sign-obstruction theorem.
   - Boundary dot-transport (`dotMat_bdOut` / `dotMat_bdIn` and their powers) across `FoamCat`
     chain maps, `SupportedCat` morphisms, `Diagram.Match.pullback`, `gradePart`, R1 clips,
     `bottomCancel`, and placed RIII front/back comparison maps (`SweepDotTransportPackage`).

5. **Master Unifying Assembly Theorems**:
   - `sweepChainRecut_closedBraid_master`, `sweepChainRecut_r3_r2_r1_bridge`,
     `sweepChainRecut_orientation_dot_master`, and `sweepChainRecut_full_assembly`, together with
     `SweepChainRecutCertificate` tying all four packages into a single coherent interface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.SweepAround.SweepChainRecutAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.SweepAround
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
open ExoticS4.Gl2.Tangle.ReidemeisterEvent
open ExoticS4.Gl2.Tangle.MovieTool
open scoped Web

/-!
### Section 1: Transfer-Pair Identity Law & Closed Braid Bottom-Sweep Cancellation Package
-/

section TransferAndBottom

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Conjugacy transport of homotopy-identity endomorphisms composes transitively along two
chain homotopy equivalences. -/
theorem identity_of_conjugacy_trans {A : Type*} [Category A] [Preadditive A]
    {K L M : Cx A} (e₁ : Cx.HEquiv K L) (e₂ : Cx.HEquiv L M)
    (s : K ⟶ K) (t : L ⟶ L) (u : M ⟶ M)
    (h₁ : Cx.Homotopic s (e₁.hom ≫ t ≫ e₁.inv))
    (h₂ : Cx.Homotopic t (e₂.hom ≫ u ≫ e₂.inv))
    (hu : Cx.Homotopic u (𝟙 M)) : Cx.Homotopic s (𝟙 K) :=
  identity_of_conjugacy e₁ s t h₁ (identity_of_conjugacy e₂ t u h₂ hu)

/-- A chain homotopy equivalence transports an identity endomorphism symmetrically in either
direction. -/
theorem identity_of_conjugacy_symm {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} (e : Cx.HEquiv K L) (s : K ⟶ K) (t : L ⟶ L)
    (h : Cx.Homotopic t (e.inv ≫ s ≫ e.hom)) (hs : Cx.Homotopic s (𝟙 K)) :
    Cx.Homotopic t (𝟙 L) :=
  identity_of_conjugacy e.symm t s h hs

/-- If the front and back maps of a `TransferPair` become homotopic after conjugating by chain
homotopy equivalences at both endpoints, then front and back are already homotopic. -/
theorem front_back_of_conjugate
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (S : TransferPair Event)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {L R' : Cx (FoamCat P k Empty)}
    (eR : Cx.HEquiv S.right.complex R') (eL : Cx.HEquiv S.left.complex L)
    (h : Cx.Homotopic (eR.inv ≫ S.front.map eventMap ≫ eL.hom)
      (eR.inv ≫ S.back.map eventMap ≫ eL.hom)) :
    Cx.Homotopic (S.front.map eventMap) (S.back.map eventMap) := by
  have h₁ : Cx.Homotopic (S.front.map eventMap)
      (eR.hom ≫ (eR.inv ≫ S.front.map eventMap ≫ eL.hom) ≫ eL.inv) := by
    have hL : Cx.Homotopic (S.front.map eventMap ≫ eL.hom ≫ eL.inv) (S.front.map eventMap) := by
      simpa only [Category.comp_id] using eL.hom_inv.comp_right (S.front.map eventMap)
    have hR : Cx.Homotopic ((eR.hom ≫ eR.inv) ≫ S.front.map eventMap)
        (S.front.map eventMap) := by
      simpa only [Category.id_comp] using eR.hom_inv.comp_left (S.front.map eventMap)
    have hassoc : eR.hom ≫ (eR.inv ≫ S.front.map eventMap ≫ eL.hom) ≫ eL.inv =
        (eR.hom ≫ eR.inv) ≫ (S.front.map eventMap ≫ eL.hom ≫ eL.inv) := by
      simp only [Category.assoc]
    rw [hassoc]
    exact hR.symm.trans (hL.symm.comp_right (eR.hom ≫ eR.inv))
  have h₂ : Cx.Homotopic (eR.hom ≫ (eR.inv ≫ S.back.map eventMap ≫ eL.hom) ≫ eL.inv)
      (S.back.map eventMap) := by
    have hL : Cx.Homotopic (S.back.map eventMap ≫ eL.hom ≫ eL.inv) (S.back.map eventMap) := by
      simpa only [Category.comp_id] using eL.hom_inv.comp_right (S.back.map eventMap)
    have hR : Cx.Homotopic ((eR.hom ≫ eR.inv) ≫ S.back.map eventMap)
        (S.back.map eventMap) := by
      simpa only [Category.id_comp] using eR.hom_inv.comp_left (S.back.map eventMap)
    have hassoc : eR.hom ≫ (eR.inv ≫ S.back.map eventMap ≫ eL.hom) ≫ eL.inv =
        (eR.hom ≫ eR.inv) ≫ (S.back.map eventMap ≫ eL.hom ≫ eL.inv) := by
      simp only [Category.assoc]
    rw [hassoc]
    exact (hL.comp_right (eR.hom ≫ eR.inv)).trans hR
  exact h₁.trans (((h.comp_left eL.inv).comp_right eR.hom).trans h₂)

/-- MWW Corollary 3.4 combined with endpoint homotopy-equivalence transport: front/back comparison
up to endpoint `Cx.HEquiv`s plus back-transfer cancellation gives `S.IdentityLaw`. -/
theorem identityLaw_of_conjugate_front_back
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (S : TransferPair Event)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {L R' : Cx (FoamCat P k Empty)}
    (eR : Cx.HEquiv S.right.complex R') (eL : Cx.HEquiv S.left.complex L)
    (hconj : Cx.Homotopic (eR.inv ≫ S.front.map eventMap ≫ eL.hom)
      (eR.inv ≫ S.back.map eventMap ≫ eL.hom))
    (hcancel : Cx.Homotopic (S.back.map eventMap ≫ S.undoBack.map eventMap)
      (𝟙 S.right.complex)) :
    S.IdentityLaw eventMap :=
  S.identityLaw_of_front_back eventMap (front_back_of_conjugate S eventMap eR eL hconj) hcancel

/-- If the full spherical loop `S.loop` is conjugate via a `Cx.HEquiv` to an almost-braid loop
homotopic to the identity, then `S.IdentityLaw` holds (MWW Proposition 3.2). -/
theorem identityLaw_of_loop_conjugacy
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (S : TransferPair Event)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {L : Cx (FoamCat P k Empty)} (e : Cx.HEquiv S.right.complex L) (t : L ⟶ L)
    (hconj : Cx.Homotopic (S.loop.map eventMap) (e.hom ≫ t ≫ e.inv))
    (ht : Cx.Homotopic t (𝟙 L)) :
    S.IdentityLaw eventMap :=
  identity_of_conjugacy e (S.loop.map eventMap) t hconj ht

/-- Bundled algebraic transfer-pair certificate witnessing MWW Corollary 3.4 and Proposition 3.2. -/
structure TransferPairCertificate
    (Event : {C : Type} → Diagram P k C → Diagram P k C → Type*) where
  /-- The typed front/back/undoBack transfer pair. -/
  pair : TransferPair Event
  /-- The chain-map evaluation of movie events. -/
  eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)
  /-- Front and back transfers are chain-homotopic. -/
  front_eq_back : Cx.Homotopic (pair.front.map eventMap) (pair.back.map eventMap)
  /-- The back transfer followed by its geometric reverse is homotopic to identity. -/
  back_cancel : Cx.Homotopic (pair.back.map eventMap ≫ pair.undoBack.map eventMap)
    (𝟙 pair.right.complex)

/-- Every `TransferPairCertificate` satisfies the exact `+1` spherical `IdentityLaw`. -/
theorem TransferPairCertificate.identityLaw
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (C : TransferPairCertificate (P := P) (k := k) Event) :
    C.pair.IdentityLaw C.eventMap :=
  C.pair.identityLaw_of_front_back C.eventMap C.front_eq_back C.back_cancel

/-- Transporting a `TransferPairCertificate`'s loop along any `Cx.HEquiv` produces an endomorphism
homotopic to `+𝟙`. -/
theorem TransferPairCertificate.transport_identity
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (C : TransferPairCertificate (P := P) (k := k) Event)
    {L : Cx (FoamCat P k Empty)} (e : Cx.HEquiv L C.pair.right.complex)
    (s : L ⟶ L) (hs : Cx.Homotopic s (e.hom ≫ C.pair.loop.map C.eventMap ≫ e.inv)) :
    Cx.Homotopic s (𝟙 L) :=
  identity_of_conjugacy e s (C.pair.loop.map C.eventMap) hs C.identityLaw

/-! #### Closed braid sweep exterior weight & turnback-state algebra (`ClosedSweep`) -/

/-- The closing-strand crossing positions `closingPosition i` are strictly distinct. -/
theorem closingPosition_injective {n : ℕ} : Function.Injective (closingPosition (n := n)) := by
  intro i j h
  exact Fin.rev_injective (Fin.castSucc_injective _ h)

/-- Every crossing with a closing strand has front external degree at most `0`, back external
degree at least `0`, and exact degree sum `0`. -/
theorem closingWeight_balance {n : ℕ} (o : Bool) :
    ∀ (l : List (Fin n)) (v : (closingRow (P := P) (k := k) o true l).SpectatorState),
      (closingWeight o l v).1 ≤ 0 ∧ 0 ≤ (closingWeight o l v).2.1 ∧
        (closingWeight o l v).1 + (closingWeight o l v).2.1 = 0
  | [], _ => ⟨le_rfl, le_rfl, rfl⟩
  | i :: l, v => by
    obtain ⟨h₁, h₂, h₃⟩ := closingWeight_balance o l v.2
    unfold closingWeight
    by_cases h : turnback (closingPosition_ne i) false v.1 = true
    · rw [ite_eq_left h]
      refine ⟨by change -1 + (closingWeight o l v.2).1 ≤ 0; omega,
        by change 0 ≤ 1 + (closingWeight o l v.2).2.1; omega,
        by change (-1 + (closingWeight o l v.2).1) + (1 + (closingWeight o l v.2).2.1) = 0; omega⟩
    · rw [ite_eq_right h]
      refine ⟨by change 0 + (closingWeight o l v.2).1 ≤ 0; omega,
        by change 0 ≤ 0 + (closingWeight o l v.2).2.1; omega,
        by change (0 + (closingWeight o l v.2).1) + (0 + (closingWeight o l v.2).2.1) = 0; omega⟩

/-- The exterior weight of the first `n` crossings satisfies exact front/back degree negation. -/
theorem exteriorWeight_front_eq_neg_back {n : ℕ} (o : Bool)
    (v : (closing (P := P) (k := k) o n true).SpectatorState) :
    (exteriorWeight o n v).1 = -(exteriorWeight o n v).2.1 := by
  have h := (closingWeight_balance o (List.finRange n) v).2.2
  exact eq_neg_of_add_eq_zero_left h

/-- Every letter weight in `CrossingKind.weight` has exact degree sum `0`. -/
theorem crossingKind_weight_balance (κ : CrossingKind) (b : Bool) :
    (κ.weight b).1 + (κ.weight b).2.1 = 0 := by
  cases κ with
  | external c =>
    cases b <;> simp [CrossingKind.weight]
  | internal r =>
    simp [CrossingKind.weight]

/-- Every resolution of a sweep word has front external degree equal to the negative of its back
external degree. -/
theorem wordWeight_balance {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool) :
    ∀ (w : List (SweepLetter C)) (i : (frontWord (P := P) (k := k) s w).complex.X.ι),
      (wordWeight s w i).1 + (wordWeight s w i).2.1 = 0
  | [], _ => rfl
  | x :: w, i => by
    have h₁ := crossingKind_weight_balance x.kind (turnback x.ne x.kind.front i.1)
    have h₂ := wordWeight_balance s w i.2
    change ((x.kind.weight (turnback x.ne x.kind.front i.1)).1 + (wordWeight s w i.2).1) +
      ((x.kind.weight (turnback x.ne x.kind.front i.1)).2.1 + (wordWeight s w i.2).2.1) = 0
    omega

/-- For every resolution of the closed braid front diagram `closedFront o w`, the total front
external degree is the exact negative of the total back external degree. -/
theorem closedWeight_front_eq_neg_back {n : ℕ} (o : Bool)
    (w : List (SweepLetter (Fin (n + 2))))
    (i : (closedFront (P := P) (k := k) o w).complex.X.ι) :
    (closedWeight o w i).1 = -(closedWeight o w i).2.1 := by
  have h₁ := (closingWeight_balance o (List.finRange n)
    ((closing o n true).spectatorState _ i)).2.2
  have h₂ := wordWeight_balance (P := P) (k := k) (alternatingSides o) w
    ((closing o n true).localState _ i)
  have hsum : (closedWeight o w i).1 + (closedWeight o w i).2.1 = 0 := by
    change ((exteriorWeight o n ((closing o n true).spectatorState _ i)).1 +
        (wordWeight (alternatingSides o) w ((closing o n true).localState _ i)).1) +
      ((exteriorWeight o n ((closing o n true).spectatorState _ i)).2.1 +
        (wordWeight (alternatingSides o) w ((closing o n true).localState _ i)).2.1) = 0
    unfold exteriorWeight
    omega
  exact eq_neg_of_add_eq_zero_left hsum

/-- The list of turnbacks at the crossings with the closing strands has exact length `l.length`. -/
theorem closingState_length {n : ℕ} (o p : Bool) :
    ∀ (l : List (Fin n)) (v : (closingRow (P := P) (k := k) o p l).SpectatorState),
      (closingState o p l v).length = l.length
  | [], _ => rfl
  | _ :: l, v => congrArg Nat.succ (closingState_length o p l v.2)

/-- The exterior state list of the first `n` closing crossings has length `n`. -/
theorem exteriorState_length {n : ℕ} (o p : Bool)
    (v : (closing (P := P) (k := k) o n p).SpectatorState) :
    (exteriorState o n p v).length = n := by
  simpa only [exteriorState, List.length_finRange] using
    closingState_length o p (List.finRange n) v

/-- Matching a front crossing with a back crossing via `strandChangeBack` preserves the `turnback`
resolution bit. -/
theorem turnback_strandChangeBack {C : Type} [Fintype C] [DecidableEq C] {a b : C} (h : a ≠ b)
    (v : (strandCrossing (P := P) (k := k) h false).complex.X.ι) :
    turnback h true ((strandChangeBack (P := P) (k := k) h).index v) = turnback h false v := by
  cases v <;> rfl

/-- The closing-row front/back match preserves the full list of turnbacks at all closing-strand
crossings. -/
theorem closingState_match {n : ℕ} (o : Bool) :
    ∀ (l : List (Fin n)) (v : (closingRow (P := P) (k := k) o true l).SpectatorState),
      closingState o false l ((closingRowMatch (P := P) (k := k) o l).spectator v) =
        closingState o true l v
  | [], _ => rfl
  | i :: l, v => by
    change turnback (closingPosition_ne i) true
        ((strandChangeBack (closingPosition_ne i)).index v.1) ::
        closingState o false l ((closingRowMatch o l).spectator v.2) =
      turnback (closingPosition_ne i) false v.1 :: closingState o true l v.2
    rw [turnback_strandChangeBack, closingState_match o l v.2]

/-- Matching the front and back closed exteriors via `closingMatch` preserves `exteriorState`. -/
theorem exteriorState_match {n : ℕ} (o : Bool)
    (v : (closing (P := P) (k := k) o n true).SpectatorState) :
    exteriorState o n false ((closingMatch (P := P) (k := k) o n).spectator v) =
      exteriorState o n true v :=
  closingState_match o (List.finRange n) v

/-- Unified closed-braid sweep package collecting MWW Corollary 3.14 agreement, spectator
preservation, turnback-state matching, and exact external-degree balance. -/
structure ClosedBraidSweepPackage (n : ℕ) (o : Bool) (β : List (Fin n × Bool)) where
  /-- MWW Corollary 3.14 agreement for the closed front and back RIII sweeps. -/
  agreement : SweepAgreement (closedMatch (P := P) (k := k) o (wordAbove β))
    (closedMatch o (wordBelow β)) (frontSweep o β) (backSweep o β)
    (closedWeight o (wordAbove β)) (closedWeight o (wordBelow β))
  /-- Preservation of the first `n` closing-crossing turnbacks by `frontSweep`. -/
  front_preserves : Preserves
    (fun i => exteriorState (P := P) (k := k) o n true ((closing o n true).spectatorState _ i))
    (fun i => exteriorState o n true ((closing o n true).spectatorState _ i))
    (frontSweep o β).f
  /-- Preservation of the first `n` closing-crossing turnbacks by `backSweep`. -/
  back_preserves : Preserves
    (fun i => exteriorState (P := P) (k := k) o n false ((closing o n false).spectatorState _ i))
    (fun i => exteriorState o n false ((closing o n false).spectatorState _ i))
    (backSweep o β).f
  /-- Front and back exterior states agree across `closingMatch`. -/
  exterior_match : ∀ v, exteriorState (P := P) (k := k) o n false
    ((closingMatch o n).spectator v) = exteriorState o n true v
  /-- Exact front/back external-degree negation above the braid. -/
  above_balance : ∀ i, (closedWeight (P := P) (k := k) o (wordAbove β) i).1 =
    -(closedWeight o (wordAbove β) i).2.1
  /-- Exact front/back external-degree negation below the braid. -/
  below_balance : ∀ i, (closedWeight (P := P) (k := k) o (wordBelow β) i).1 =
    -(closedWeight o (wordBelow β) i).2.1

/-- Canonical construction of `ClosedBraidSweepPackage` for any braid word `β`. -/
theorem closedBraidSweepPackage {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    ClosedBraidSweepPackage (P := P) (k := k) n o β where
  agreement := sweep_agreement o β
  front_preserves := frontSweep_preserves o β
  back_preserves := backSweep_preserves o β
  exterior_match := exteriorState_match o
  above_balance := closedWeight_front_eq_neg_back o (wordAbove β)
  below_balance := closedWeight_front_eq_neg_back o (wordBelow β)

/-! #### Bottom bigon, cancellation, sign & matched coordinates (`BottomBigon`–`BottomMatch`) -/

/-- Flipping the boolean parameter `g` inverts the 3-cycle gluing permutation `bigonGlue b g`. -/
theorem bigonGlue_inv_eq_flip {B : Type} [DecidableEq B] (b : B) (g : Bool) :
    (bigonGlue b g)⁻¹ = bigonGlue b (!g) := by
  cases g <;> simp [bigonGlue, mul_inv_rev]

/-- `bigonGlue b g` composed with `bigonGlue b (!g)` is the identity permutation. -/
theorem bigonGlue_mul_flip {B : Type} [DecidableEq B] (b : B) (g : Bool) :
    bigonGlue b g * bigonGlue b (!g) = 1 := by
  rw [← bigonGlue_inv_eq_flip, mul_inv_cancel]

/-- `bigonGlue b g` is a 3-cycle: its cube is the identity permutation. -/
theorem bigonGlue_cube_eq_one {B : Type} [DecidableEq B] (b : B) (g : Bool) :
    bigonGlue b g * (bigonGlue b g * bigonGlue b g) = 1 := by
  ext x
  rcases x with (_ | _) | d
  · cases g <;> simp
  · cases g <;> simp
  · by_cases hd : d = b
    · subst hd; cases g <;> simp
    · simp [hd]

/-- The cut `b` is mapped to `.inl g` by `bigonCuts b g`, while all other cuts are preserved. -/
theorem bigonCuts_apply_self {B : Type} [DecidableEq B] (b : B) (g : Bool) :
    bigonCuts b g b = .inl g := by
  simp [bigonCuts]

/-- Any cut distinct from `b` is mapped to `.inr d` by `bigonCuts b g`. -/
theorem bigonCuts_apply_ne {B : Type} [DecidableEq B] {b d : B} (hd : d ≠ b) (g : Bool) :
    bigonCuts b g d = .inr d := by
  simp [bigonCuts, hd]

/-- The complementary bigon cut `.inl (!g)` is closed off and never lies in the range of
`bigonCuts b g`. -/
theorem bigonCuts_not_mem_flip {B : Type} [DecidableEq B] (b : B) (g : Bool) :
    Sum.inl (!g) ∉ Set.range (bigonCuts b g) := by
  rintro ⟨d, hd⟩
  by_cases hdb : d = b
  · subst hdb
    rw [bigonCuts_apply_self] at hd
    cases g <;> cases hd
  · rw [bigonCuts_apply_ne hdb] at hd
    cases hd

/-- Gluing the retained cut `bigonCuts b g b` sends it directly to the closed cut `.inl (!g)`. -/
theorem bigonGlue_bigonCuts_self {B : Type} [DecidableEq B] (b : B) (g : Bool) :
    bigonGlue b g (bigonCuts b g b) = .inl (!g) := by
  rw [bigonCuts_apply_self]
  cases g <;> simp

/-- `FoamCat.RII.orientedSign` squares to `1` over every commutative ring. -/
theorem orientedSign_sq {S : Type*} [CommRing S] (q : Bool × Bool) :
    (FoamCat.RII.orientedSign (R := S) q) * FoamCat.RII.orientedSign q = 1 := by
  unfold FoamCat.RII.orientedSign
  split_ifs <;> ring

/-- Every `pairSign` value is a `±1` involution. -/
theorem pairSign_sq (m : ℕ) (p : Bool)
    (a : (firstCrossing (P := P) (k := k) m p).complex.X.ι)
    (b : (firstCrossing (P := P) (k := k) m !p).complex.X.ι) :
    (pairSign (P := P) (k := k) m p a b : R) * pairSign m p a b = 1 := by
  cases p <;> exact orientedSign_sq _

/-- The product of pair signs `restSign` over all levels of `bottomRest` squares to `1`. -/
theorem restSign_sq (p : Bool) :
    ∀ (m : ℕ) (s : Fin (m + 2) → Bool)
      (r : (bottomRest (P := P) (k := k) p m s).complex.X.ι),
      (restSign (P := P) (k := k) p m s r : R) * restSign p m s r = 1
  | 0, _, _ => one_mul 1
  | m + 1, s, r => by
    unfold restSign
    have h₁ := pairSign_sq (P := P) (k := k) (m + 1) p r.2.2 r.1
    have h₂ := restSign_sq p m (s ∘ Fin.succ) r.2.1.1
    linear_combination h₂ * (pairSign (P := P) (k := k) (m + 1) p r.2.2 r.1) ^ 2 + h₁

/-- Inverting the transpose-sign relation when the sign function squares to `1`: `f` is also the
signed transpose of `g`. -/
theorem transposeSign_symm_of_sq {C : Type} {M N : Mat_ (FoamCat P k C)}
    {f : M ⟶ N} {g : N ⟶ M} {s : M.ι → R}
    (h : TransposeSign f g s) (hsq : ∀ i, s i * s i = 1) :
    ∀ i j σ τ, (f i j).val σ τ = s i * (g j i).val τ σ := by
  intro i j σ τ
  rw [h i j σ τ, ← mul_assoc, hsq i, one_mul]

/-- Bilateral transpose formula for `bottomCancel`: the forward cancellation entries equal
`orientedSign` times the transposed inverse entries. -/
theorem bottomCancel_hom_eq_sign_inv {C B B' : Type} [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
    (W : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o) (i j σ τ) :
    ((bottomCancel s e e' o p W hc hb).hom.f i j).val σ τ =
      FoamCat.RII.orientedSign (bottomState s e e' o p W hc hb i) *
        ((bottomCancel s e e' o p W hc hb).inv.f j i).val τ σ :=
  transposeSign_symm_of_sq (bottomCancel_sign s e e' o p W hc hb)
    (fun _ => orientedSign_sq _) i j σ τ

/-- Bilateral transpose formula for `bottomSweep`: forward entries equal `restSign` times the
transposed inverse entries. -/
theorem bottomSweep_hom_eq_sign_inv (p : Bool) (m : ℕ) (s : Fin (m + 3) → Bool)
    (hs : ∀ i : Fin (m + 2), s i.succ = !s i.castSucc) (Y : Diagram P k (Fin (m + 2)))
    (i j σ τ) :
    ((bottomSweep p m s hs Y).hom.f i j).val σ τ =
      restSign p (m + 1) s i.2 * ((bottomSweep p m s hs Y).inv.f j i).val τ σ :=
  transposeSign_symm_of_sq (bottomSweep_sign p m s hs Y)
    (fun i => restSign_sq p (m + 1) s i.2) i j σ τ

/-- On the support of the front RII removal, the matched front and back bigon resolutions carry the
exact same `FoamCat.RII.orientedSign`. -/
theorem bottomState_match_orientedSign {C B B' : Type} [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o : Bool)
    (W : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    (i : (aroundStack (P := P) (k := k) s e (closedStrand e') false W).complex.X.ι)
    (h : (bottomState s e e' o false W hc hb i).1 ≠ (bottomState s e e' o false W hc hb i).2) :
    FoamCat.RII.orientedSign (R := R)
        (bottomState s e e' o true W hc hb ((aroundMatch s e (closedStrand e') W).index i)) =
      FoamCat.RII.orientedSign (bottomState s e e' o false W hc hb i) :=
  congrArg FoamCat.RII.orientedSign (bottomState_match s e W e' o hc hb i h)

/-- On every nonzero entry of the front `bottomCancel`, the matched back resolution has the same
bigon state and identical `orientedSign`. -/
theorem bottomCancel_nonzero_match_sign {C B B' : Type} [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o : Bool)
    (W : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    (i : (aroundStack (P := P) (k := k) s e (closedStrand e') false W).complex.X.ι)
    (j : (beside e' (.close (closedCuts e') (padded (P := P) (k := k) s e W))).complex.X.ι)
    (hn : (bottomCancel s e e' o false W hc hb).hom.f i j ≠ 0) :
    bottomState s e e' o true W hc hb ((aroundMatch s e (closedStrand e') W).index i) =
      bottomState s e e' o false W hc hb i ∧
    FoamCat.RII.orientedSign (R := R)
        (bottomState s e e' o true W hc hb ((aroundMatch s e (closedStrand e') W).index i)) =
      FoamCat.RII.orientedSign (bottomState s e e' o false W hc hb i) := by
  have hne : (bottomState s e e' o false W hc hb i).1 ≠
      (bottomState s e e' o false W hc hb i).2 := by
    have hsup := bottomCancel_support s e e' o false W hc hb i j hn
    exact of_eq_true hsup
  exact ⟨bottomState_match s e W e' o hc hb i hne,
    bottomState_match_orientedSign s e e' o W hc hb i hne⟩

/-- Over any finite subset of crossings of `aroundStack`, the sum of degree differences between
matched front and back resolutions is even (`BottomMatch.aroundMatch_degrees_even`). -/
theorem aroundMatch_degrees_even_sum {C B : Type} [Fintype C] [DecidableEq C]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (b : B) (W : Diagram P k B)
    (i : (aroundStack (P := P) (k := k) s e b false W).complex.X.ι)
    (T : Finset (aroundStack (P := P) (k := k) s e b false W).Crossing) :
    Even (∑ c ∈ T, ((aroundStack (P := P) (k := k) s e b true W).degrees
        ((aroundMatch s e b W).index i) c -
      (aroundStack (P := P) (k := k) s e b false W).degrees i c)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | insert c T hc ih =>
    rw [Finset.sum_insert hc]
    exact (aroundMatch_degrees_even s e b W i c).add ih

/-- Full matched bottom-cancellation support law: on every nonzero entry of the front
`bottomCancel`, the matched front/back resolutions have equal-parity degrees at every crossing,
identical bigon states, and identical `orientedSign`. -/
theorem bottomCancel_matched_parity_and_sign {C B B' : Type} [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o : Bool)
    (W : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    (i : (aroundStack (P := P) (k := k) s e (closedStrand e') false W).complex.X.ι)
    (j : (beside e' (.close (closedCuts e') (padded (P := P) (k := k) s e W))).complex.X.ι)
    (hn : (bottomCancel s e e' o false W hc hb).hom.f i j ≠ 0) :
    (∀ c, Even ((aroundStack (P := P) (k := k) s e (closedStrand e') true W).degrees
        ((aroundMatch s e (closedStrand e') W).index i) c -
      (aroundStack (P := P) (k := k) s e (closedStrand e') false W).degrees i c)) ∧
    bottomState s e e' o true W hc hb ((aroundMatch s e (closedStrand e') W).index i) =
      bottomState s e e' o false W hc hb i ∧
    FoamCat.RII.orientedSign (R := R)
        (bottomState s e e' o true W hc hb ((aroundMatch s e (closedStrand e') W).index i)) =
      FoamCat.RII.orientedSign (bottomState s e e' o false W hc hb i) :=
  ⟨aroundMatch_degrees_even s e (closedStrand e') W i,
   bottomCancel_nonzero_match_sign s e e' o W hc hb i j hn⟩

/-- The exact length of `bottomWord p m c` is `2 * m + 1`: `m + 1` external crossings plus `m`
crossings with the closing strands. -/
theorem bottomWord_length (p : Bool) (m : ℕ) (c : Bool) :
    (bottomWord p m c).length = 2 * m + 1 := by
  simp only [bottomWord, List.length_append, List.length_map, externalRow, closingLetters,
    List.length_finRange]
  omega

/-- Unified bottom-sweep cancellation package for an `(m + 1)`-strand braid closure, combining
`BottomSweep`, `BottomBigon`, `BottomCancel`, `BottomSign`, and `BottomMatch`. -/
structure BottomSweepCancellationPackage (m : ℕ) (o : Bool)
    (β : List (Fin (m + 1) × Bool)) where
  /-- Front bottom RII removal homotopy equivalence. -/
  frontRemovals : Cx.HEquiv (closedFront (P := P) (k := k) o (wordBelow β)).complex
    (bottomEnd false m (alternatingSides o)
      (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).complex
  /-- Back bottom RII removal homotopy equivalence. -/
  backRemovals : Cx.HEquiv (closedBack (P := P) (k := k) o (wordBelow β)).complex
    (bottomEnd true m (alternatingSides o)
      (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).complex
  /-- Bottom-sweep sign law for the front orientation (`p = false`). -/
  frontSweep_sign : TransposeSign
    (bottomSweep (P := P) (k := k) false m (alternatingSides o) (alternatingSides_succ o)
      (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).hom.f
    (bottomSweep false m (alternatingSides o) (alternatingSides_succ o)
      (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).inv.f
    (fun i => restSign false (m + 1) (alternatingSides o) i.2)
  /-- Bottom-sweep sign law for the back orientation (`p = true`). -/
  backSweep_sign : TransposeSign
    (bottomSweep (P := P) (k := k) true m (alternatingSides o) (alternatingSides_succ o)
      (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).hom.f
    (bottomSweep true m (alternatingSides o) (alternatingSides_succ o)
      (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).inv.f
    (fun i => restSign true (m + 1) (alternatingSides o) i.2)
  /-- Involutivity of `restSign` for both front and back orientations. -/
  restSign_involutive : ∀ (p : Bool)
    (r : (bottomRest (P := P) (k := k) p (m + 1) (alternatingSides o)).complex.X.ι),
    (restSign p (m + 1) (alternatingSides o) r : R) *
      restSign p (m + 1) (alternatingSides o) r = 1
  /-- Exact bottom word length `2 * (m + 1) + 1`. -/
  word_length : ∀ (p c : Bool), (bottomWord p (m + 1) c).length = 2 * (m + 1) + 1
  /-- Matched front/back crossing degrees around the first closed strand have even difference. -/
  around_degrees_even :
    ∀ (i : (aroundStack (P := P) (k := k) (alternatingSides o) (firstSplit (m + 2))
        (closedStrand (firstSplit (m + 1))) false
        (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).complex.X.ι)
      c,
      Even ((aroundStack (P := P) (k := k) (alternatingSides o) (firstSplit (m + 2))
          (closedStrand (firstSplit (m + 1))) true
          (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).degrees
          ((aroundMatch (alternatingSides o) (firstSplit (m + 2))
            (closedStrand (firstSplit (m + 1)))
            (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).index i) c -
        (aroundStack (P := P) (k := k) (alternatingSides o) (firstSplit (m + 2))
          (closedStrand (firstSplit (m + 1))) false
          (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).degrees i c)

/-- Canonical construction of `BottomSweepCancellationPackage` for any braid word `β`. -/
def bottomSweepCancellationPackage {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    BottomSweepCancellationPackage (P := P) (k := k) m o β where
  frontRemovals := bottomRemovals o β
  backRemovals := bottomRemovalsBack o β
  frontSweep_sign := bottomSweep_sign false m (alternatingSides o) (alternatingSides_succ o) _
  backSweep_sign := bottomSweep_sign true m (alternatingSides o) (alternatingSides_succ o) _
  restSign_involutive := fun p r => restSign_sq p (m + 1) (alternatingSides o) r
  word_length := fun p c => bottomWord_length p (m + 1) c
  around_degrees_even := aroundMatch_degrees_even (alternatingSides o) (firstSplit (m + 2))
    (closedStrand (firstSplit (m + 1)))
    (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))

end TransferAndBottom

/-!
### Section 2: Filtered RIII Chain Equations & Twelve-Coefficient Placed Comparison Package
-/

section FilteredR3Comparison

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- `sweepExternalPhase` is a `±1` involution over every commutative ring. -/
theorem sweepExternalPhase_sq {S : Type*} [CommRing S] (x y : SweepResolution) :
    sweepExternalPhase (R := S) x y * sweepExternalPhase x y = 1 :=
  riiSign_sq (R := S) (x.1.1.toNat + y.1.2.toNat)

/-- Every ring homomorphism `φ : Coeff →+* S` sends the Gaussian-integer `phase x y` to
`sweepExternalPhase x.resolution y.resolution`. -/
theorem map_phase_eq_sweepExternalPhase {S : Type*} [CommRing S] (φ : Coeff →+* S)
    (x y : State) : φ (phase x y) = sweepExternalPhase x.resolution y.resolution := by
  simp only [phase, sweepExternalPhase, riiSign, map_pow, map_neg, map_one]

/-- The Gaussian-integer phase `phase x y` squares to `1`. -/
theorem phase_sq (x y : State) : phase x y * phase x y = 1 :=
  riiSign_sq (R := Coeff) (x.resolution.1.1.toNat + y.resolution.1.2.toNat)

omit [Invertible (2 : R)] in
/-- Vanishing of `chainEquation` is equivalent to exact commutativity of the normalized
coefficient matrix with the source and target differentials. -/
theorem chainEquation_zero_iff_comm (φ : Coeff →+* R) (r : Bool) (v : Fin 20 → R)
    (back : Bool) (i j : ResolvedState) (b : SweepResolution) :
    chainEquation φ r v back i.val j.val b = 0 ↔
      ∑ z : ResolvedState, φ (differential false ((!back, !back), r) i.val z.val b) *
          coefficient φ r v back z.val j.val b =
        ∑ z : ResolvedState, coefficient φ r v back i.val z.val b *
          φ (differential true ((r, !back), !back) z.val j.val b) := by
  rw [chainEquation_eq, sub_eq_zero]

/-- Symmetric (back-in-terms-of-front) form of the twelve-coefficient certificate
`coefficient_eq_phase_mul`. -/
theorem coefficient_back_eq_phase_mul_front (φ : Coeff →+* R) (r : Bool) (v : Fin 20 → R)
    (hpar : coefficient φ r v false parallel parallel parallel.resolution =
      coefficient φ r v true parallel parallel parallel.resolution)
    (hchain : ∀ back x y b, x ∈ states → y ∈ states → b ∈ resolutions →
      chainEquation φ r v back x y b = 0)
    (x y : State) (b : SweepResolution) (hx : x ∈ states) (hy : y ∈ states)
    (hb : b ∈ resolutions) (hxy : sweepEqualGradePair x.resolution y.resolution) :
    coefficient φ r v true x y b =
      sweepExternalPhase x.resolution y.resolution * coefficient φ r v false x y b := by
  rw [coefficient_eq_phase_mul φ r v hpar hchain x y b hx hy hb hxy,
    map_phase_eq_sweepExternalPhase, ← mul_assoc, sweepExternalPhase_sq, one_mul]

/-- The local RIII phase factorizes as the product of two endpoint RII signs with any shared
spectator turnback count `κ` (MWW lines 586–601, 686–694). -/
theorem sweepExternalPhase_eq_riiSign_mul {S : Type*} [CommRing S] (x y : SweepResolution)
    (κ : ℕ) :
    sweepExternalPhase (R := S) x y =
      riiSign (κ + x.1.1.toNat) * riiSign (κ + y.1.2.toNat) := by
  simp only [sweepExternalPhase, riiSign, pow_add]
  have hκ : ((-1 : S) ^ κ) * ((-1 : S) ^ κ) = 1 := riiSign_sq (R := S) κ
  linear_combination -hκ * ((-1 : S) ^ x.1.1.toNat * (-1 : S) ^ y.1.2.toNat)

/-- In matching coordinates, the equal-grade comparison factorizes as the product of the two RII
endpoint signs for any shared spectator turnback count `κ`. -/
theorem matchingEntry_eq_riiSign_mul (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : (matchingEntry true r F parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution) =
      (matchingEntry false r G parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution))
    (i j : ResolvedState) (hij : sweepEqualGradePair i.val.resolution j.val.resolution)
    (b : SweepResolution) (κ : ℕ) :
    (matchingEntry true r F i j).val (bit b) (bit b) =
      (riiSign (κ + i.val.resolution.1.1.toNat) * riiSign (κ + j.val.resolution.1.2.toNat)) *
        (matchingEntry false r G i j).val (bit b) (bit b) := by
  rw [← sweepExternalPhase_eq_riiSign_mul i.val.resolution j.val.resolution κ]
  exact matchingEntry_eq_phase_mul r F G hF hG hpar i j hij b

/-- Symmetric (back-in-terms-of-front) form of MWW Proposition 3.13 in the matching presentation. -/
theorem matchingEntry_back_eq_phase_mul_front (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : (matchingEntry true r F parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution) =
      (matchingEntry false r G parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution))
    (i j : ResolvedState) (hij : sweepEqualGradePair i.val.resolution j.val.resolution)
    (b : SweepResolution) :
    (matchingEntry false r G i j).val (bit b) (bit b) =
      sweepExternalPhase (R := R) i.val.resolution j.val.resolution *
        (matchingEntry true r F i j).val (bit b) (bit b) := by
  rw [matchingEntry_eq_phase_mul r F G hF hG hpar i j hij b, ← mul_assoc,
    sweepExternalPhase_sq, one_mul]

/-- Local filtered RIII chain-equation and twelve-coefficient certificate (MWW Proposition 3.13),
bridging `R3ChainEquations` and `R3CoefficientCertificate`. -/
structure R3CoefficientCertificatePackage (r : Bool) where
  /-- Front filtered RIII chain map. -/
  front : (signedWord (P := P) (k := k) false true true r).complex ⟶
    (signedWord true r true true).complex
  /-- Back filtered RIII chain map. -/
  back : (signedWord (P := P) (k := k) false false false r).complex ⟶
    (signedWord true r false false).complex
  /-- Front external-degree filtration witness. -/
  front_filtered : Filtered
    (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
    (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) front.f
  /-- Back external-degree filtration witness. -/
  back_filtered : Filtered
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) back.f
  /-- Agreement on the parallel resolution in matching coordinates. -/
  parallel_matching :
    (matchingEntry true r front parallelState parallelState).val
      (bit parallel.resolution) (bit parallel.resolution) =
    (matchingEntry false r back parallelState parallelState).val
      (bit parallel.resolution) (bit parallel.resolution)
  /-- Extracted 20-generator coefficient vector over `k`. -/
  coeffs : Fin 20 → k
  /-- Matching entries are represented by `coeffs` up to powers of `quantumUnit P`. -/
  entries_eq : ∀ backFlag (i j : ResolvedState) b,
    (matchingEntry (!backFlag) r
        (match backFlag with | false => front | true => back) i j).val (bit b) (bit b) =
      coefficient (pigmentHom P) r (fun n => algebraMap k R (coeffs n)) backFlag i.val j.val b *
        (quantumUnit P : R) ^ (Int.toNat (j.val.shift.degree - i.val.shift.degree))
  /-- The 20-generator vector satisfies all normalized chain equations. -/
  chain_zero : ∀ backFlag (i j : ResolvedState) b,
    chainEquation (pigmentHom P) r (fun n => algebraMap k R (coeffs n)) backFlag i.val j.val b = 0

/-- Build an `R3CoefficientCertificatePackage` from any pair of filtered RIII chain maps agreeing
on `parallelState`. -/
def r3CoefficientCertificatePackage (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : (matchingEntry true r F parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution) =
      (matchingEntry false r G parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution)) :
    R3CoefficientCertificatePackage (P := P) (k := k) r :=
  let h := exists_coefficients r (fun b => match b with | false => F | true => G)
    (fun b => match b with | false => hF | true => hG)
  { front := F
    back := G
    front_filtered := hF
    back_filtered := hG
    parallel_matching := hpar
    coeffs := h.choose
    entries_eq := h.choose_spec.1
    chain_zero := h.choose_spec.2 }

/-- Every `R3CoefficientCertificatePackage` delivers the commutator form of the chain equations and
bilateral phase comparison on all equal-grade resolution pairs. -/
theorem R3CoefficientCertificatePackage.comparison {r : Bool}
    (C : R3CoefficientCertificatePackage (P := P) (k := k) r)
    (i j : ResolvedState) (hij : sweepEqualGradePair i.val.resolution j.val.resolution)
    (b : SweepResolution) :
    (matchingEntry true r C.front i j).val (bit b) (bit b) =
      sweepExternalPhase (R := R) i.val.resolution j.val.resolution *
        (matchingEntry false r C.back i j).val (bit b) (bit b) ∧
    (matchingEntry false r C.back i j).val (bit b) (bit b) =
      sweepExternalPhase (R := R) i.val.resolution j.val.resolution *
        (matchingEntry true r C.front i j).val (bit b) (bit b) :=
  ⟨matchingEntry_eq_phase_mul r C.front C.back C.front_filtered C.back_filtered
      C.parallel_matching i j hij b,
   matchingEntry_back_eq_phase_mul_front r C.front C.back C.front_filtered C.back_filtered
      C.parallel_matching i j hij b⟩

/-! #### Pullback functoriality and placed RIII comparison (`PlacedComparison`, `PlacedR3`) -/

/-- `Diagram.Match.pullback` preserves zero matrices. -/
theorem pullback_zero {C : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y') :
    m.pullback l (0 : X'.complex.X ⟶ Y'.complex.X) = 0 := by
  funext i j
  exact Subtype.ext (funext fun _ => funext fun _ => rfl)

/-- `Diagram.Match.pullback` is additive in the matrix argument. -/
theorem pullback_add {C : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y') (g₁ g₂ : X'.complex.X ⟶ Y'.complex.X) :
    m.pullback l (g₁ + g₂) = m.pullback l g₁ + m.pullback l g₂ := by
  funext i j
  exact Subtype.ext (funext fun _ => funext fun _ => rfl)

/-- `Diagram.Match.pullback` preserves integer scalar multiplication. -/
theorem pullback_zsmul {C : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y') (c : ℤ) (g : X'.complex.X ⟶ Y'.complex.X) :
    m.pullback l (c • g) = c • m.pullback l g := by
  funext i j
  exact Subtype.ext (funext fun _ => funext fun _ => rfl)

/-- `Diagram.Match.pullback` maps the identity matrix to the identity matrix in `SupportedCat`. -/
theorem pullback_id {C : Type} {X X' : Diagram P k C} (m : X.Match X') :
    m.pullback m (𝟙 X'.complex.X) = 𝟙 (FoamCat.forgetDegree.mapMat_.obj X.complex.X) := by
  funext i j
  by_cases hij : i = j
  · subst hij
    rw [Mat_.id_apply_self]
    refine Subtype.ext (funext fun σ => funext fun τ => ?_)
    change ((𝟙 X'.complex.X) (m.index i) (m.index i)).val
        (σ ∘ (m.web i).arc.symm) (τ ∘ (m.web i).arc.symm) =
      (X.complex.X.X i).web.proj σ τ
    rw [Mat_.id_apply_self]
    change (X'.complex.X.X (m.index i)).web.proj
        (σ ∘ (m.web i).arc.symm) (τ ∘ (m.web i).arc.symm) =
      (X.complex.X.X i).web.proj σ τ
    by_cases hστ : σ = τ
    · subst hστ
      rw [Web.proj_apply_self, Web.proj_apply_self]
      have hs : (σ ∘ (m.web i).arc.symm) ∘ (m.web i).arc = σ :=
        funext fun x => congrArg σ ((m.web i).arc.symm_apply_apply x)
      exact Web.chi_congr (by simpa only [hs] using ((m.web i).adm (σ ∘ (m.web i).arc.symm)).symm)
    · have hne : σ ∘ (m.web i).arc.symm ≠ τ ∘ (m.web i).arc.symm := fun h =>
        hστ (funext fun x => by
          have := congrFun h ((m.web i).arc x)
          simpa only [Function.comp_apply, Equiv.symm_apply_apply] using this)
      simp only [Web.proj, Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hστ]
  · rw [Mat_.id_apply_of_ne _ i j hij]
    refine Subtype.ext (funext fun σ => funext fun τ => ?_)
    have hne : m.index i ≠ m.index j := fun h => hij (m.index.injective h)
    change ((𝟙 X'.complex.X) (m.index i) (m.index j)).val _ _ = 0
    rw [Mat_.id_apply_of_ne _ (m.index i) (m.index j) hne]
    rfl

/-- An entry of `m.pullback l g` vanishes if and only if the corresponding entry of `g` vanishes. -/
theorem pullback_eq_zero_iff {C : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y') (g : X'.complex.X ⟶ Y'.complex.X)
    (i : X.complex.X.ι) (j : Y.complex.X.ι) :
    m.pullback l g i j = 0 ↔ g (m.index i) (l.index j) = 0 := by
  constructor
  · intro h
    refine Subtype.ext (funext fun σ => funext fun τ => ?_)
    have h0 : (m.pullback l g i j).val (σ ∘ (m.web i).arc) (τ ∘ (l.web j).arc) = 0 :=
      congrFun (congrFun (congrArg Subtype.val h) (σ ∘ (m.web i).arc)) (τ ∘ (l.web j).arc)
    change (g (m.index i) (l.index j)).val
      ((σ ∘ (m.web i).arc) ∘ (m.web i).arc.symm)
      ((τ ∘ (l.web j).arc) ∘ (l.web j).arc.symm) = 0 at h0
    have hσ : (σ ∘ (m.web i).arc) ∘ (m.web i).arc.symm = σ :=
      funext fun x => congrArg σ ((m.web i).arc.apply_symm_apply x)
    have hτ : (τ ∘ (l.web j).arc) ∘ (l.web j).arc.symm = τ :=
      funext fun x => congrArg τ ((l.web j).arc.apply_symm_apply x)
    rw [hσ, hτ] at h0
    exact h0
  · intro hz
    exact Subtype.ext (funext fun _ => funext fun _ => by
      simp only [Diagram.Match.pullback, hz]; rfl)

/-- `signedWordMatch` on equal signs induces the identity bijection on resolution indices. -/
theorem signedWordMatch_refl_index (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    (signedWordMatch (P := P) (k := k) w p q r p q r).index i = i :=
  (sweepResolutionEquiv w p q r).apply_symm_apply i

/-- `signedWordMatch` composes transitively on resolution indices across crossing-sign changes. -/
theorem signedWordMatch_trans_index (w p q r p' q' r' p'' q'' r'' : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    (signedWordMatch (P := P) (k := k) w p' q' r' p'' q'' r'').index
        ((signedWordMatch w p q r p' q' r').index i) =
      (signedWordMatch w p q r p'' q'' r'').index i := by
  simp only [signedWordMatch, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- `placedLabels` inverts `sweepResolutionIndex` on the local resolution state. -/
theorem sweepResolutionIndex_placedLabels {D : Type} (H : DiagramContext P k (Fin 3) D)
    (w p q r : Bool) (i : (placedObj H w p q r).ι) :
    sweepResolutionIndex w p q r (placedLabels H w p q r i) = H.localState _ i :=
  (sweepResolutionEquiv w p q r).apply_symm_apply _

/-- Exact lookup formulas for `insertActive` at `j`, `j + 1`, and away from `{j, j + 1}`. -/
theorem insertActive_spec {n j : ℕ} (a b : Bool) (u : Fin (2 * n + 1) → Bool)
    (q : Fin (2 * n + 1)) :
    (q.val = j → insertActive j a b u q = a) ∧
    (q.val = j + 1 → insertActive j a b u q = b) ∧
    (q.val ≠ j → q.val ≠ j + 1 → insertActive j a b u q = u q) := by
  refine ⟨fun h => by simp [insertActive, h], fun h => ?_,
    fun h₁ h₂ => by simp [insertActive, h₁, h₂]⟩
  simp [insertActive, h]

/-- Symmetric (back-in-terms-of-front) placed RIII entry comparison (MWW Proposition 3.13). -/
theorem placed_entry_back_eq_phase_mul_front {D : Type} (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    {H H' : DiagramContext P k (Fin 3) D} (h : H.Match H')
    (i : (H.plug (signedWord false true true r)).complex.X.ι)
    (j : (H.plug (signedWord true r true true)).complex.X.ι) (x y : SweepResolution)
    (hx : H.localState _ i = sweepResolutionIndex false true true r x)
    (hy : H.localState _ j = sweepResolutionIndex true r true true y)
    (hxy : sweepEqualGradePair x y) (σ τ) :
    ((H'.map G).f
        ((h.plug (signedWordMatch false true true r false false r)).index i)
        ((h.plug (signedWordMatch true r true true r false false)).index j)).val σ τ =
      sweepExternalPhase x y * ((H.map F).f i j).val
        (σ ∘ ((h.plug (signedWordMatch false true true r false false r)).web i).arc)
        (τ ∘ ((h.plug (signedWordMatch true r true true r false false)).web j).arc) := by
  rw [placed_entry_eq_phase_mul r F G hF hG hpar h i j x y hx hy hxy σ τ,
    ← mul_assoc, sweepExternalPhase_sq, one_mul]

/-- At endpoints of equal front and back `placedDegree`, `placedComparison` gives exact equality of
the full placed front and back entries in `SupportedCat`. -/
theorem placedComparison_entry_eq {D : Type} {r : Bool} {n j : ℕ}
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    {H H' : DiagramContext P k (Fin 3) D} (h : H.Match H')
    (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ)
    (i : (placedObj H false true true r).ι) (l : (placedObj H true r true true).ι)
    (hfront : placedDegree a false true true r true true r i =
      placedDegree a true r true true r true true l)
    (hback : placedDegree b false true true r false false r i =
      placedDegree b true r true true r false false l) :
    (placedComparison F G hF hG hpar h hj u a b).front i l =
      (placedComparison F G hF hG hpar h hj u a b).back i l :=
  (placedComparison F G hF hG hpar h hj u a b).entry_eq i l hfront hback

/-- Composing a `placedComparison` with any consecutive `FilteredComparison` preserves the
equal-grade agreement (MWW Corollary 3.14). -/
theorem placedComparison_comp_entry_eq {D : Type} {r : Bool} {n j : ℕ}
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    {H H' : DiagramContext P k (Fin 3) D} (h : H.Match H')
    (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ)
    {K : Mat_ (SupportedCat P k D)} {pK mK : K.ι → ℤ}
    (next : FilteredComparison (placedDegree a true r true true r true true)
      (placedDegree b true r true true r false false) pK mK)
    (i : (placedObj H false true true r).ι) (l : K.ι)
    (hfront : placedDegree a false true true r true true r i = pK l)
    (hback : placedDegree b false true true r false false r i = mK l) :
    ((placedComparison F G hF hG hpar h hj u a b).comp next).front i l =
      ((placedComparison F G hF hG hpar h hj u a b).comp next).back i l :=
  ((placedComparison F G hF hG hpar h hj u a b).comp next).entry_eq i l hfront hback

/-- Unified placed-RIII filtered chain certificate combining `R3ChainEquations`,
`R3CoefficientCertificate`, `PlacedR3`, and `PlacedComparison`. -/
structure PlacedR3ChainCertificate {D : Type} (r : Bool) (n j : ℕ)
    (H H' : DiagramContext P k (Fin 3) D) (h : H.Match H')
    (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ) where
  /-- Active crossing index bound `j < 2 * n`. -/
  hj : j < 2 * n
  /-- Local front filtered RIII chain map. -/
  front : (signedWord (P := P) (k := k) false true true r).complex ⟶
    (signedWord true r true true).complex
  /-- Local back filtered RIII chain map. -/
  back : (signedWord (P := P) (k := k) false false false r).complex ⟶
    (signedWord true r false false).complex
  /-- Front filtration witness. -/
  front_filtered : Filtered
    (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
    (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) front.f
  /-- Back filtration witness. -/
  back_filtered : Filtered
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) back.f
  /-- Parallel-resolution agreement of `front` and `back`. -/
  parallel_eq : sweepResolutionEntry true r front ((false, false), false) ((false, false), false) =
    sweepResolutionEntry false r back ((false, false), false) ((false, false), false)
  /-- Extracted 20-generator solution of the normalized chain equations. -/
  coeffs : Fin 20 → k
  /-- The 20-generator vector satisfies all normalized chain equations. -/
  chain_zero : ∀ backFlag (i j : ResolvedState) b,
    chainEquation (pigmentHom P) r (fun m => algebraMap k R (coeffs m)) backFlag i.val j.val b = 0
  /-- The resulting `FilteredComparison` in matched exteriors. -/
  comparison : FilteredComparison (placedDegree a false true true r true true r)
    (placedDegree b false true true r false false r)
    (placedDegree a true r true true r true true)
    (placedDegree b true r true true r false false)

/-- Construct a `PlacedR3ChainCertificate` from any filtered front/back RIII maps agreeing on the
parallel resolution and any pair of matched exteriors. -/
def placedR3ChainCertificate {D : Type} (r : Bool) (n j : ℕ)
    {H H' : DiagramContext P k (Fin 3) D} (h : H.Match H')
    (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false)) :
    PlacedR3ChainCertificate (P := P) (k := k) r n j H H' h u a b :=
  let hc := exists_coefficients r (fun b => match b with | false => F | true => G)
    (fun b => match b with | false => hF | true => hG)
  { hj := hj
    front := F
    back := G
    front_filtered := hF
    back_filtered := hG
    parallel_eq := hpar
    coeffs := hc.choose
    chain_zero := hc.choose_spec.2
    comparison := placedComparison F G hF hG hpar h hj u a b }

/-- Canonical instantiation of `PlacedR3ChainCertificate` using the actual sweep RIII maps
`uprightMaps r` constructed in `SweepMaps`. -/
def uprightPlacedR3Certificate {D : Type} (r : Bool) (n j : ℕ)
    {H H' : DiagramContext P k (Fin 3) D} (h : H.Match H')
    (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ) :
    PlacedR3ChainCertificate (P := P) (k := k) r n j H H' h u a b :=
  placedR3ChainCertificate r n j h hj u a b
    (uprightMaps r).front (uprightMaps r).back
    (uprightMaps r).front_filtered (uprightMaps r).back_filtered
    (uprightMaps r).parallel

/-- Every `PlacedR3ChainCertificate` delivers the exact placed entry phase law of `PlacedR3`. -/
theorem PlacedR3ChainCertificate.placed_entry {D : Type} {r : Bool} {n j : ℕ}
    {H H' : DiagramContext P k (Fin 3) D} {h : H.Match H'}
    {u : H.SpectatorState → Fin (2 * n + 1) → Bool} {a b : H.SpectatorState → ℤ}
    (C : PlacedR3ChainCertificate (P := P) (k := k) r n j H H' h u a b)
    (i : (H.plug (signedWord false true true r)).complex.X.ι)
    (l : (H.plug (signedWord true r true true)).complex.X.ι) (x y : SweepResolution)
    (hx : H.localState _ i = sweepResolutionIndex false true true r x)
    (hy : H.localState _ l = sweepResolutionIndex true r true true y)
    (hxy : sweepEqualGradePair x y) (σ τ) :
    ((H.map C.front).f i l).val
        (σ ∘ ((h.plug (signedWordMatch false true true r false false r)).web i).arc)
        (τ ∘ ((h.plug (signedWordMatch true r true true r false false)).web l).arc) =
      sweepExternalPhase x y * ((H'.map C.back).f
        ((h.plug (signedWordMatch false true true r false false r)).index i)
        ((h.plug (signedWordMatch true r true true r false false)).index l)).val σ τ :=
  placed_entry_eq_phase_mul r C.front C.back C.front_filtered C.back_filtered C.parallel_eq
    h i l x y hx hy hxy σ τ

end FilteredR3Comparison

/-!
### Section 3: Orientation Dictionary, RII Weight Agreement & RI End-Clip Degree-Zero Package
-/

section OrientationR2R1

/-! #### Planar linear chart action & orientation dictionary (`OrientationDictionary`) -/

/-- The identity planar coordinate change. -/
def planeChangeId : PlaneChange := ⟨1, 0, 0, 1⟩

/-- Matrix composition of two planar linear coordinate changes. -/
def planeChangeComp (A B : PlaneChange) : PlaneChange where
  xx := A.xx * B.xx + A.xy * B.yx
  xy := A.xx * B.xy + A.xy * B.yy
  yx := A.yx * B.xx + A.yy * B.yx
  yy := A.yx * B.xy + A.yy * B.yy

/-- The identity coordinate change has determinant `1`. -/
theorem planeChangeId_det : planeChangeId.det = 1 := by
  dsimp [planeChangeId, PlaneChange.det]; ring

/-- Determinant is multiplicative under `planeChangeComp`. -/
theorem planeChangeComp_det (A B : PlaneChange) :
    (planeChangeComp A B).det = A.det * B.det := by
  dsimp [planeChangeComp, PlaneChange.det]; ring

/-- `planeChangeId` acts trivially on plane vectors. -/
theorem planeChangeId_map (v : ℝ × ℝ) : planeChangeId.map v = v := by
  rcases v with ⟨x, y⟩
  dsimp [planeChangeId, PlaneChange.map]
  ext <;> ring

/-- `planeChangeComp` realizes composition of linear plane actions. -/
theorem planeChangeComp_map (A B : PlaneChange) (v : ℝ × ℝ) :
    (planeChangeComp A B).map v = A.map (B.map v) := by
  rcases v with ⟨x, y⟩
  dsimp [planeChangeComp, PlaneChange.map]
  ext <;> ring

/-- Composing two coordinate changes multiplies `normalArea` by the product of determinants. -/
theorem normalArea_planeChangeComp (A B : PlaneChange) (t w : ℝ × ℝ) :
    normalArea ((planeChangeComp A B).map t) ((planeChangeComp A B).map w) =
      A.det * B.det * normalArea t w := by
  rw [PlaneChange.normalArea_map, planeChangeComp_det]

/-- Composing two orientation-reversing linear coordinate changes is orientation-preserving and
therefore preserves `PlanarNormalChart.convention`. -/
theorem convention_map_comp_neg_neg (q : PlanarNormalChart) (A B : PlaneChange)
    (hA : A.det < 0) (hB : B.det < 0) :
    (q.map (planeChangeComp A B)
      (ne_of_gt (by rw [planeChangeComp_det]; exact mul_pos_of_neg_of_neg hA hB))).convention =
      q.convention :=
  q.convention_map_pos (planeChangeComp A B)
    (by rw [planeChangeComp_det]; exact mul_pos_of_neg_of_neg hA hB)

/-- Applying an orientation-reversing chart change to a reversed normal chart restores the
original `DotConvention`. -/
theorem convention_reverse_map_neg (q : PlanarNormalChart) (A : PlaneChange) (hA : A.det < 0) :
    (q.reverse.map A (ne_of_lt hA)).convention = q.convention := by
  rw [q.reverse.convention_map_neg A hA, q.convention_reverse, DotConvention.flip_flip]

/-- Reversing a `PlanarNormalChart` twice recovers the exact chart. -/
theorem planarNormalChart_reverse_reverse (q : PlanarNormalChart) :
    q.reverse.reverse = q := by
  cases q
  simp [PlanarNormalChart.reverse]

/-- At `h = 0`, `DotConvention.dualValue` is ordinary negation. -/
theorem dualValue_zero_eq_neg {A : Type*} [AddCommGroup A] (x : A) :
    DotConvention.dualValue (0 : A) x = -x :=
  zero_sub x

/-- `dualValue h` satisfies the exact midpoint symmetry `x + dualValue h x = h`. -/
theorem add_dualValue {A : Type*} [AddCommGroup A] (h x : A) :
    x + DotConvention.dualValue h x = h :=
  add_sub_cancel x h

section ShadedOrientation

variable {R : Type*} [CommRing R] [Invertible (2 : R)] (P : Pigments R)
variable {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- Composite marked-dot square for subdivision followed by arc relabeling. -/
theorem conventionDotMat_subdivide_relabel (W : Web C E) (a b : E)
    (e : Option E ≃ E') (c : DotConvention) :
    W.conventionDotMat P c b ⬝ (W.insertMat a ⬝ (W.subdivide a).relabelMat e) =
      (W.insertMat a ⬝ (W.subdivide a).relabelMat e) ⬝
        ((W.subdivide a).relabel e).conventionDotMat P c (e (some b)) := by
  rw [← Matrix.mul_assoc, Web.conventionDotMat_subdivide, Matrix.mul_assoc,
    Web.conventionDotMat_relabel, ← Matrix.mul_assoc]

/-- Exact parity classification of sphere normalization over any nontrivial ring: the phased
sphere with dot convention `c` equals `+W.proj` if and only if the cup/cap/dual parity is even. -/
theorem phase_sphere_eq_proj_iff [Nontrivial R] (W : Web C E) (cup cap : Bool)
    (c : DotConvention) :
    Web.phaseMat cup (W.birthMat P) ⬝
        (W.addCircle.conventionDotMat P c none ⬝ Web.phaseMat cap (W.deathMat P)) = W.proj ↔
      Bool.xor (Bool.xor cup cap) (c == .dual) = false := by
  rw [Web.phase_sphere]
  cases h : Bool.xor (Bool.xor cup cap) (c == .dual)
  · simp [Web.phaseMat]
  · simp only [Web.phaseMat, ite_true, Bool.true_eq_false, iff_false]
    intro heq
    have h1 : -(1 : R) = 1 := by
      simpa only [Matrix.neg_apply, Web.proj_apply_self,
        Web.chi_pos (show W.Adm (fun _ => false) from fun _ _ => rfl)] using
        congrArg (fun M => M (fun _ => false) (fun _ => false)) heq
    exact Invertible.ne_zero (2 : R) (by linear_combination -h1)

/-- Unified orientation-dictionary package collecting chart-change covariance, dual-value
involutivity, R1 normal-chart tests, sphere gauge classification, and R10 phase reconciliation. -/
structure OrientationDictionaryPackage (W : Web C E) (a : E)
    (strand circle : PlanarNormalChart) where
  /-- Strand normal area is negative (dual dot). -/
  strand_neg : normalArea strand.tangent strand.white < 0
  /-- Circle normal area is positive (ordinary dot). -/
  circle_pos : 0 < normalArea circle.tangent circle.white
  /-- Determinant covariance of `normalArea`. -/
  area_covariant : ∀ (A : PlaneChange) (t w : ℝ × ℝ),
    normalArea (A.map t) (A.map w) = A.det * normalArea t w
  /-- Involutivity of BHPW dual dot `h - x`. -/
  dual_involution : ∀ (h x : R), DotConvention.dualValue h (DotConvention.dualValue h x) = x
  /-- Spatial reflection negates the shaded dot matrix. -/
  mirror_negates : ∀ (q : PlanarNormalChart) (A : PlaneChange) (hA : A.det < 0),
    W.conventionDotMat P (q.map A (ne_of_lt hA)).convention a =
      -W.conventionDotMat P q.convention a
  /-- R1 saddle kernel and sphere normalization hold for `(strand, circle)`. -/
  r1_tests :
    W.birthMat P ⬝ (W.r1DotDecoration P strand.convention circle.convention a ⬝
      W.addCircle.saddleMat P (some a) none) = 0 ∧
    W.birthMat P ⬝ (W.r1DotDecoration P strand.convention circle.convention a ⬝
      W.deathMat P) = W.proj
  /-- Both dual-sphere compensating gauges normalize to `+W.proj`. -/
  dual_gauges :
    Web.phaseMat true (W.birthMat P) ⬝
      (W.addCircle.conventionDotMat P .dual none ⬝ W.deathMat P) = W.proj ∧
    W.birthMat P ⬝
      (W.addCircle.conventionDotMat P .dual none ⬝ Web.phaseMat true (W.deathMat P)) = W.proj

/-- Canonical construction of `OrientationDictionaryPackage` from negative strand and positive
circle normal charts. -/
theorem orientationDictionaryPackage (W : Web C E) (a : E)
    (strand circle : PlanarNormalChart)
    (hs : normalArea strand.tangent strand.white < 0)
    (hc : 0 < normalArea circle.tangent circle.white) :
    OrientationDictionaryPackage P W a strand circle where
  strand_neg := hs
  circle_pos := hc
  area_covariant := PlaneChange.normalArea_map
  dual_involution := DotConvention.dualValue_involutive
  mirror_negates := fun q A hA => Web.conventionDotMat_mirror P W a q A hA
  r1_tests := Web.normal_r1_tests P W a strand circle hs hc
  dual_gauges := Web.dual_sphere_two_gauges P W

end ShadedOrientation

/-! #### RII sweep weight agreement calculus (`R2Agreement`, `SweepAgreement`) -/

section R2WeightCalculus

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- The zero `SweepWeight` carries sign `+1`. -/
theorem sweepWeight_sign_zero : (0 : SweepWeight).sign = 1 := rfl

/-- Negating a `SweepWeight` preserves its `±1` sign. -/
theorem sweepWeight_sign_neg (w : SweepWeight) : (-w).sign = w.sign := by
  change (((-w.2.2).toMul : ℤˣ) : ℤ) = (w.2.2.toMul : ℤˣ)
  rcases Int.units_eq_one_or w.2.2.toMul with h | h <;> simp [h]

/-- Combining `SweepAgreement.ofSign` with `SweepAgreement.congr_weight` in a single step. -/
theorem sweepAgreement_ofSign_congr {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g a : X.complex.X.ι → SweepWeight} {g' b : Y.complex.X.ι → SweepWeight}
    (h : ∀ i j σ τ, (ψ.f (m.index i) (l.index j)).val σ τ = (((g i).sign * (g' j).sign : ℤ) : R) *
      (φ.f i j).val (σ ∘ (m.web i).arc) (τ ∘ (l.web j).arc))
    (hp : Preserves (fun i => ((g i).1, (g i).2.1)) (fun j => ((g' j).1, (g' j).2.1)) φ.f)
    (ea : ∀ i, g i = a i) (eb : ∀ j, g' j = b j) :
    SweepAgreement m l φ ψ a b :=
  (SweepAgreement.ofSign h hp).congr_weight ea eb

/-- Composing two `ofSign`-verified maps (e.g., consecutive RII/RIII steps) cancels all
intermediate signs automatically. -/
theorem sweepAgreement_comp_ofSign {X X' Y Y' Z Z' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'} {q : Z.Match Z'}
    {φ₁ : X.complex ⟶ Y.complex} {ψ₁ : X'.complex ⟶ Y'.complex}
    {φ₂ : Y.complex ⟶ Z.complex} {ψ₂ : Y'.complex ⟶ Z'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    {g'' : Z.complex.X.ι → SweepWeight}
    (h₁ : ∀ i j σ τ, (ψ₁.f (m.index i) (l.index j)).val σ τ =
      (((g i).sign * (g' j).sign : ℤ) : R) *
        (φ₁.f i j).val (σ ∘ (m.web i).arc) (τ ∘ (l.web j).arc))
    (hp₁ : Preserves (fun i => ((g i).1, (g i).2.1)) (fun j => ((g' j).1, (g' j).2.1)) φ₁.f)
    (h₂ : ∀ j t σ τ, (ψ₂.f (l.index j) (q.index t)).val σ τ =
      (((g' j).sign * (g'' t).sign : ℤ) : R) *
        (φ₂.f j t).val (σ ∘ (l.web j).arc) (τ ∘ (q.web t).arc))
    (hp₂ : Preserves (fun j => ((g' j).1, (g' j).2.1)) (fun t => ((g'' t).1, (g'' t).2.1)) φ₂.f) :
    SweepAgreement m q (φ₁ ≫ φ₂) (ψ₁ ≫ ψ₂) g g'' :=
  (SweepAgreement.ofSign h₁ hp₁).comp (SweepAgreement.ofSign h₂ hp₂)

/-- At endpoints where both front and back external degrees agree, `SweepAgreement` equates the
full forget-degree front entry with the signed pullback of the back entry. -/
theorem sweepAgreement_entry_eq_of_equal_grade {X X' Y Y' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (h : SweepAgreement m l φ ψ g g') (i : X.complex.X.ι) (j : Y.complex.X.ι)
    (hfront : (g i).1 = (g' j).1) (hback : (g i).2.1 = (g' j).2.1) :
    (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j =
      ((g i).sign * (g' j).sign) • m.pullback l ψ.f i j := by
  have he := congrFun (congrFun h.agree i) j
  simpa only [gradePart, hfront, hback, ite_true] using he

/-- When the endpoint weight signs coincide on an equal-grade pair, the front entry and the
pulled-back back entry are literally equal (their signs cancel by `SweepWeight.sign_sq`). -/
theorem sweepAgreement_entry_eq_of_same_sign {X X' Y Y' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (h : SweepAgreement m l φ ψ g g') (i : X.complex.X.ι) (j : Y.complex.X.ι)
    (hfront : (g i).1 = (g' j).1) (hback : (g i).2.1 = (g' j).2.1)
    (hsign : (g i).sign = (g' j).sign) :
    (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j =
      m.pullback l ψ.f i j := by
  rw [sweepAgreement_entry_eq_of_equal_grade h i j hfront hback, hsign,
    SweepWeight.sign_sq, one_smul]

/-- Bundled RII / weighted sweep-agreement package supporting weight reindexing, context placement,
composition, and equal-grade sign cancellation. -/
structure R2WeightAgreementPackage {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y')
    (φ : X.complex ⟶ Y.complex) (ψ : X'.complex ⟶ Y'.complex)
    (g : X.complex.X.ι → SweepWeight) (g' : Y.complex.X.ι → SweepWeight) where
  /-- Core `SweepAgreement` witness. -/
  agree : SweepAgreement m l φ ψ g g'
  /-- Equal-grade signed entry comparison. -/
  equal_grade_entry : ∀ i j, (g i).1 = (g' j).1 → (g i).2.1 = (g' j).2.1 →
    (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j =
      ((g i).sign * (g' j).sign) • m.pullback l ψ.f i j
  /-- Exact entry equality when endpoint weight signs coincide. -/
  same_sign_entry : ∀ i j, (g i).1 = (g' j).1 → (g i).2.1 = (g' j).2.1 →
    (g i).sign = (g' j).sign →
    (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j = m.pullback l ψ.f i j

/-- Construct an `R2WeightAgreementPackage` from `SweepAgreement.ofSign` hypotheses. -/
theorem r2WeightAgreementPackageOfSign {X X' Y Y' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}
    (h : ∀ i j σ τ, (ψ.f (m.index i) (l.index j)).val σ τ = (((g i).sign * (g' j).sign : ℤ) : R) *
      (φ.f i j).val (σ ∘ (m.web i).arc) (τ ∘ (l.web j).arc))
    (hp : Preserves (fun i => ((g i).1, (g i).2.1)) (fun j => ((g' j).1, (g' j).2.1)) φ.f) :
    R2WeightAgreementPackage m l φ ψ g g' :=
  let hA := SweepAgreement.ofSign h hp
  { agree := hA
    equal_grade_entry := fun i j hf hb => sweepAgreement_entry_eq_of_equal_grade hA i j hf hb
    same_sign_entry := fun i j hf hb hs => sweepAgreement_entry_eq_of_same_sign hA i j hf hb hs }

end R2WeightCalculus

/-! #### RI end-clip degree-zero support & sandwich reduction (`R1Clips`) -/

section R1EndClipSection

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- All four standard R1 Reidemeister events satisfy `IsR1`. -/
theorem isR1_four_events :
    (ReidemeisterEvent.r1PositiveRemove (P := P) (k := k)).IsR1 ∧
    (ReidemeisterEvent.r1PositiveInsert (P := P) (k := k)).IsR1 ∧
    (ReidemeisterEvent.r1NegativeRemove (P := P) (k := k)).IsR1 ∧
    (ReidemeisterEvent.r1NegativeInsert (P := P) (k := k)).IsR1 :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Sandwiching a composite of two filtered matrices between placed R1 end clips projects BOTH
middle factors to their grade-preserving parts (MWW Lemma 3.8 + §3.6). -/
theorem r1_sandwich_gradePart_comp {C C' D : Type}
    {X₀ X₁ : Diagram P k C} {Y₀ Y₁ : Diagram P k C'}
    (e : ReidemeisterEvent X₀ X₁) (he : e.IsR1) (H : DiagramContext P k C D)
    (r : ReidemeisterEvent Y₀ Y₁) (hr : r.IsR1) (J : DiagramContext P k C' D)
    {M : Mat_ (FoamCat P k D)} (dM : M.ι → ℤ)
    (m₁ : (H.plug X₁).complex.X ⟶ M) (m₂ : M ⟶ (J.plug Y₀).complex.X)
    (hm₁ : Filtered (H.externalDegree X₁) dM m₁)
    (hm₂ : Filtered dM (J.externalDegree Y₀) m₂) :
    ((H.map e.map).f ≫ (m₁ ≫ m₂)) ≫ (J.map r.map).f =
      ((H.map e.map).f ≫
        (gradePart (H.externalDegree X₁) dM m₁ ≫
          gradePart dM (J.externalDegree Y₀) m₂)) ≫ (J.map r.map).f := by
  rw [r1_sandwich_gradePart e he H r hr J (m₁ ≫ m₂), gradePart_comp hm₁ hm₂]

/-- Forget-degree version of `r1_sandwich_gradePart`: placing R1 end clips at both ends of a
`SupportedCat` middle matrix restricts the middle matrix to its external-degree-preserving part. -/
theorem r1_sandwich_forget_gradePart {C C' D : Type}
    {X₀ X₁ : Diagram P k C} {Y₀ Y₁ : Diagram P k C'}
    (e : ReidemeisterEvent X₀ X₁) (he : e.IsR1) (H : DiagramContext P k C D)
    (r : ReidemeisterEvent Y₀ Y₁) (hr : r.IsR1) (J : DiagramContext P k C' D)
    (m : FoamCat.forgetDegree.mapMat_.obj (H.plug X₁).complex.X ⟶
      FoamCat.forgetDegree.mapMat_.obj (J.plug Y₀).complex.X) :
    ((FoamCat.forgetDegree.mapMat_.map (H.map e.map).f ≫ m) ≫
      FoamCat.forgetDegree.mapMat_.map (J.map r.map).f) =
    ((FoamCat.forgetDegree.mapMat_.map (H.map e.map).f ≫
      gradePart (H.externalDegree X₁) (J.externalDegree Y₀) m) ≫
      FoamCat.forgetDegree.mapMat_.map (J.map r.map).f) := by
  refine zeroSupported_sandwich m ?_ ?_
  · intro i j h
    have h' : (H.map e.map).f i j ≠ 0 := fun hz =>
      h ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))
    exact (e.r1_clip_support he H i j h').2.2
  · intro j l h
    have h' : (J.map r.map).f j l ≠ 0 := fun hz =>
      h ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))
    exact (r.r1_clip_support hr J j l h').2.1

/-- When a `FilteredComparison` sits between placed R1 end clips whose external-degree-zero support
is contained in the zero-degree locus of both the front and back gradings, the front and back
sandwiched matrices are literally equal. -/
theorem r1_sandwich_filteredComparison_eq {C C' D : Type}
    {X₀ X₁ : Diagram P k C} {Y₀ Y₁ : Diagram P k C'}
    (e : ReidemeisterEvent X₀ X₁) (he : e.IsR1) (H : DiagramContext P k C D)
    (r : ReidemeisterEvent Y₀ Y₁) (hr : r.IsR1) (J : DiagramContext P k C' D)
    {pM mM : (FoamCat.forgetDegree.mapMat_.obj (H.plug X₁).complex.X).ι → ℤ}
    {pN mN : (FoamCat.forgetDegree.mapMat_.obj (J.plug Y₀).complex.X).ι → ℤ}
    (comp : FilteredComparison pM mM pN mN)
    (hH : ∀ j, H.externalDegree X₁ j = 0 → pM j = 0 ∧ mM j = 0)
    (hJ : ∀ j, J.externalDegree Y₀ j = 0 → pN j = 0 ∧ mN j = 0) :
    (FoamCat.forgetDegree.mapMat_.map (H.map e.map).f ≫ comp.front) ≫
        FoamCat.forgetDegree.mapMat_.map (J.map r.map).f =
      (FoamCat.forgetDegree.mapMat_.map (H.map e.map).f ≫ comp.back) ≫
        FoamCat.forgetDegree.mapMat_.map (J.map r.map).f := by
  have he_supp : ∀ i j, FoamCat.forgetDegree.mapMat_.map (H.map e.map).f i j ≠ 0 →
      pM j = 0 ∧ mM j = 0 := fun i j h =>
    hH j (e.r1_clip_support he H i j fun hz =>
      h ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))).2.2
  have hr_supp : ∀ j l, FoamCat.forgetDegree.mapMat_.map (J.map r.map).f j l ≠ 0 →
      pN j = 0 ∧ mN j = 0 := fun j l h =>
    hJ j (r.r1_clip_support hr J j l fun hz =>
      h ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))).2.1
  calc
    _ = (FoamCat.forgetDegree.mapMat_.map (H.map e.map).f ≫ gradePart pM pN comp.front) ≫
          FoamCat.forgetDegree.mapMat_.map (J.map r.map).f :=
        zeroSupported_sandwich comp.front (fun i j h => (he_supp i j h).1)
          (fun j l h => (hr_supp j l h).1)
    _ = (FoamCat.forgetDegree.mapMat_.map (H.map e.map).f ≫ gradePart mM mN comp.back) ≫
          FoamCat.forgetDegree.mapMat_.map (J.map r.map).f := by
        rw [comp.agree]
    _ = _ :=
        (zeroSupported_sandwich comp.back (fun i j h => (he_supp i j h).2)
          (fun j l h => (hr_supp j l h).2)).symm

/-- Linking `R1Clips` directly with `SweepAgreement`: if a `SweepAgreement` sits between placed R1
end clips whose external-degree-zero support has zero front/back weights and equal weight signs,
the front and pulled-back back sandwiched matrices are equal. -/
theorem r1_sandwich_sweepAgreement_eq {C C' D : Type}
    {X₀ X₁ : Diagram P k C} {Y₀ Y₁ : Diagram P k C'}
    {X₁' Y₀' : Diagram P k D}
    (e : ReidemeisterEvent X₀ X₁) (he : e.IsR1) (H : DiagramContext P k C D)
    (r : ReidemeisterEvent Y₀ Y₁) (hr : r.IsR1) (J : DiagramContext P k C' D)
    {m : (H.plug X₁).Match X₁'} {l : (J.plug Y₀).Match Y₀'}
    {φ : (H.plug X₁).complex ⟶ (J.plug Y₀).complex} {ψ : X₁'.complex ⟶ Y₀'.complex}
    {g : (H.plug X₁).complex.X.ι → SweepWeight} {g' : (J.plug Y₀).complex.X.ι → SweepWeight}
    (hA : SweepAgreement m l φ ψ g g')
    (hH : ∀ j, H.externalDegree X₁ j = 0 → (g j).1 = 0 ∧ (g j).2.1 = 0 ∧ (g j).sign = 1)
    (hJ : ∀ j, J.externalDegree Y₀ j = 0 → (g' j).1 = 0 ∧ (g' j).2.1 = 0 ∧ (g' j).sign = 1) :
    (FoamCat.forgetDegree.mapMat_.map (H.map e.map).f ≫
        (FoamCat.forgetDegree.mapMat_.map φ.f : webs (H.plug X₁) ⟶ webs (J.plug Y₀))) ≫
        FoamCat.forgetDegree.mapMat_.map (J.map r.map).f =
      (FoamCat.forgetDegree.mapMat_.map (H.map e.map).f ≫ m.pullback l ψ.f) ≫
        FoamCat.forgetDegree.mapMat_.map (J.map r.map).f := by
  funext i t
  simp only [Mat_.comp_apply, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he0 : FoamCat.forgetDegree.mapMat_.map (H.map e.map).f i j = 0
  · rw [he0, Limits.zero_comp, Limits.zero_comp, Limits.zero_comp, Limits.zero_comp]
  by_cases hr0 : FoamCat.forgetDegree.mapMat_.map (J.map r.map).f j' t = 0
  · rw [hr0, Limits.comp_zero, Limits.comp_zero]
  have h1 := hH j (e.r1_clip_support he H i j fun hz =>
    he0 ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))).2.2
  have h2 := hJ j' (r.r1_clip_support hr J j' t fun hz =>
    hr0 ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))).2.1
  have hmid := sweepAgreement_entry_eq_of_same_sign hA j j'
    (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm) (h1.2.2.trans h2.2.2.symm)
  rw [hmid]

/-- Unified RI end-clip degree-zero package (MWW Lemma 3.8 & §3.6). -/
structure R1EndClipPackage {C C' D : Type}
    {X₀ X₁ : Diagram P k C} {Y₀ Y₁ : Diagram P k C'}
    (e : ReidemeisterEvent X₀ X₁) (H : DiagramContext P k C D)
    (r : ReidemeisterEvent Y₀ Y₁) (J : DiagramContext P k C' D) where
  /-- Left end clip is one of the four R1 events. -/
  left_isR1 : e.IsR1
  /-- Right end clip is one of the four R1 events. -/
  right_isR1 : r.IsR1
  /-- Local degree-zero support of the left R1 clip. -/
  left_local_zero : ∀ i j, e.map.f i j ≠ 0 → X₀.complex.deg i = 0 ∧ X₁.complex.deg j = 0
  /-- Local degree-zero support of the right R1 clip. -/
  right_local_zero : ∀ i j, r.map.f i j ≠ 0 → Y₀.complex.deg i = 0 ∧ Y₁.complex.deg j = 0
  /-- Placed sandwich reduction projecting any middle matrix to its external `gradePart`. -/
  sandwich_gradePart : ∀ (m : (H.plug X₁).complex.X ⟶ (J.plug Y₀).complex.X),
    ((H.map e.map).f ≫ m) ≫ (J.map r.map).f =
      ((H.map e.map).f ≫
        gradePart (H.externalDegree X₁) (J.externalDegree Y₀) m) ≫ (J.map r.map).f

/-- Canonical construction of `R1EndClipPackage` for any pair of placed `IsR1` events. -/
theorem r1EndClipPackage {C C' D : Type}
    {X₀ X₁ : Diagram P k C} {Y₀ Y₁ : Diagram P k C'}
    (e : ReidemeisterEvent X₀ X₁) (he : e.IsR1) (H : DiagramContext P k C D)
    (r : ReidemeisterEvent Y₀ Y₁) (hr : r.IsR1) (J : DiagramContext P k C' D) :
    R1EndClipPackage e H r J where
  left_isR1 := he
  right_isR1 := hr
  left_local_zero := e.r1_local_zero he
  right_local_zero := r.r1_local_zero hr
  sandwich_gradePart := r1_sandwich_gradePart e he H r hr J

end R1EndClipSection

end OrientationR2R1

/-!
### Section 4: Sweep Dot-Transport & Saddle/Cup Commutation Package
-/

section DotTransportAndLinks

section MatrixSaddleAlgebra

variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  [Invertible (2 : R)] (P : Pigments R)

/-- Shaded dot matrices on the same web commute. -/
theorem dotMat_comm (W : Web C E) (a b : E) :
    W.dotMat P a ⬝ W.dotMat P b = W.dotMat P b ⬝ W.dotMat P a := by
  simp only [Web.dotMat, Matrix.diagonal_mul_diagonal]
  congr 1
  funext σ
  ring

/-- Shaded dot sliding across a saddle on the left: dots at `b` and `a` act identically before
`W.saddleMat P a b`. -/
theorem dotMat_mul_saddleMat_eq (W V : Web C E) (a b : E) :
    V.dotMat P b ⬝ W.saddleMat P a b = V.dotMat P a ⬝ W.saddleMat P a b := by
  apply sub_eq_zero.mp
  rw [← Matrix.sub_mul]
  exact Web.dotMat_sub_mul_saddleMat P W V a b

/-- Shaded dot sliding across a saddle on the right: dots at `b` and `a` act identically after
`W.saddleMat P a b`. -/
theorem saddleMat_mul_dotMat_eq (W V : Web C E) (a b : E) :
    W.saddleMat P a b ⬝ V.dotMat P b = W.saddleMat P a b ⬝ V.dotMat P a := by
  apply sub_eq_zero.mp
  rw [← Matrix.mul_sub]
  exact Web.saddleMat_mul_dotMat_sub P W V a b

/-- Shaded dot matrices commute with arbitrary powers of any shaded dot matrix on the same web. -/
theorem dotMat_comm_pow (W : Web C E) (a b : E) :
    ∀ n : ℕ, W.dotMat P b ⬝ W.dotMat P a ^ n = W.dotMat P a ^ n ⬝ W.dotMat P b
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, ← Matrix.mul_assoc, dotMat_comm_pow W a b n, Matrix.mul_assoc, dotMat_comm,
      ← Matrix.mul_assoc]

/-- For every power `n : ℕ`, the difference of `n`-th dot powers is annihilated by the saddle. -/
theorem dotMat_pow_sub_mul_saddleMat (W V : Web C E) (a b : E) :
    ∀ n : ℕ, (V.dotMat P b ^ n - V.dotMat P a ^ n) ⬝ W.saddleMat P a b = 0
  | 0 => by simp
  | n + 1 => by
    have ih := dotMat_pow_sub_mul_saddleMat W V a b n
    have hslide : V.dotMat P b ^ n ⬝ W.saddleMat P a b =
        V.dotMat P a ^ n ⬝ W.saddleMat P a b :=
      sub_eq_zero.mp (by rw [← Matrix.sub_mul]; exact ih)
    have hstep : V.dotMat P b ^ (n + 1) ⬝ W.saddleMat P a b =
        V.dotMat P a ^ (n + 1) ⬝ W.saddleMat P a b := by
      calc
        V.dotMat P b ^ (n + 1) ⬝ W.saddleMat P a b
            = V.dotMat P b ⬝ (V.dotMat P b ^ n ⬝ W.saddleMat P a b) := by
              rw [pow_succ', Matrix.mul_assoc]
        _ = V.dotMat P b ⬝ (V.dotMat P a ^ n ⬝ W.saddleMat P a b) := by
              rw [hslide]
        _ = V.dotMat P a ^ n ⬝ (V.dotMat P b ⬝ W.saddleMat P a b) := by
              rw [← Matrix.mul_assoc, dotMat_comm_pow, Matrix.mul_assoc]
        _ = V.dotMat P a ^ n ⬝ (V.dotMat P a ⬝ W.saddleMat P a b) := by
              rw [dotMat_mul_saddleMat_eq]
        _ = V.dotMat P a ^ (n + 1) ⬝ W.saddleMat P a b := by
              rw [← Matrix.mul_assoc, ← pow_succ]
    rw [Matrix.sub_mul, hstep, sub_self]

/-- The saddle kernel law holds under any shared `DotConvention` (`ordinary` or `dual`), linking
`OrientationDictionary` and `DotTransport`. -/
theorem conventionDotMat_sub_mul_saddleMat (W V : Web C E) (c : DotConvention) (a b : E) :
    (V.conventionDotMat P c b - V.conventionDotMat P c a) ⬝ W.saddleMat P a b = 0 := by
  cases c
  · exact Web.dotMat_sub_mul_saddleMat P W V a b
  · simp only [Web.conventionDotMat]
    have h : (-V.dotMat P b - -V.dotMat P a) = -(V.dotMat P b - V.dotMat P a) := by abel
    rw [h, Matrix.neg_mul, Web.dotMat_sub_mul_saddleMat, neg_zero]

/-- Complete bilateral R1 decorated cup/cap kernel & normalization law for `r1DotDecoration` with
dual strand dot and ordinary circle dot. -/
theorem r1DotDecoration_bilateral_laws (W : Web C E) (a : E) :
    (W.birthMat P ⬝ W.r1DotDecoration P .dual .ordinary a) ⬝
        W.addCircle.saddleMat P (some a) none = 0 ∧
    W.addCircle.saddleMat P (some a) none ⬝
        (W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P) = 0 ∧
    W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P) = W.proj ∧
    (W.birthMat P ⬝ W.r1DotDecoration P .dual .ordinary a) ⬝ W.deathMat P = W.proj := by
  rw [Web.r1DotDecoration_dual_ordinary]
  exact ⟨Web.decoratedCup_saddleMat P W a, Web.saddleMat_decoratedCap P W a,
    Web.cup_shadedDecoratedCap P W a, Web.shadedDecoratedCup_cap P W a⟩

/-- Unified sign-sensitivity obstruction over every nontrivial ring: the naive ordinary sum `X + Y`
violates both the bare and cupped saddle kernel equations, and uncompensated dualization violates
the `+1` sphere normalization. -/
theorem dotTransport_sign_obstructions [Nontrivial R] (W : Web C E) (a b : E) :
    (W.dotMat P a + W.dotMat P b) ⬝ W.saddleMat P a b ≠ 0 ∧
    W.birthMat P ⬝ ((W.addCircle.dotMat P (some a) + W.addCircle.dotMat P none) ⬝
      W.addCircle.saddleMat P (some a) none) ≠ 0 ∧
    W.birthMat P ⬝ (W.addCircle.conventionDotMat P .dual none ⬝ W.deathMat P) ≠ W.proj :=
  ⟨Web.dotMat_add_mul_saddleMat_ne_zero P W a b,
   Web.birthMat_dotMat_add_saddleMat_ne_zero P W a,
   Web.dual_sphere_ne P W⟩

end MatrixSaddleAlgebra

section BoundaryDotLinks

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Any power of an outgoing boundary dot slides through an actual generated foam morphism. -/
theorem foam_dotMat_bdOut_pow {C : Type} (X Y : FoamCat P k C) (f : X ⟶ Y) (c : C) :
    ∀ n : ℕ, X.web.dotMat P (X.web.out c) ^ n ⬝ f.val =
      f.val ⬝ Y.web.dotMat P (Y.web.out c) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', Matrix.mul_assoc, foam_dotMat_bdOut_pow X Y f c n, ← Matrix.mul_assoc,
      FoamCat.dotMat_bdOut, Matrix.mul_assoc, ← pow_succ']

/-- Any power of an incoming boundary dot slides through an actual generated foam morphism. -/
theorem foam_dotMat_bdIn_pow {C : Type} (X Y : FoamCat P k C) (f : X ⟶ Y) (c : C) :
    ∀ n : ℕ, X.web.dotMat P (X.web.next (X.web.out c)) ^ n ⬝ f.val =
      f.val ⬝ Y.web.dotMat P (Y.web.next (Y.web.out c)) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', Matrix.mul_assoc, foam_dotMat_bdIn_pow X Y f c n, ← Matrix.mul_assoc,
      FoamCat.dotMat_bdIn, Matrix.mul_assoc, ← pow_succ']

/-- Boundary dots (both outgoing and incoming) slide through every entry of any chain map
`φ : X.complex ⟶ Y.complex` in `FoamCat`. -/
theorem cxMap_entry_dotMat_bd {C : Type} {X Y : Diagram P k C}
    (φ : X.complex ⟶ Y.complex) (i : X.complex.X.ι) (j : Y.complex.X.ι) (c : C) :
    (X.complex.X.X i).web.dotMat P ((X.complex.X.X i).web.out c) ⬝ (φ.f i j).val =
      (φ.f i j).val ⬝ (Y.complex.X.X j).web.dotMat P ((Y.complex.X.X j).web.out c) ∧
    (X.complex.X.X i).web.dotMat P ((X.complex.X.X i).web.next ((X.complex.X.X i).web.out c)) ⬝
        (φ.f i j).val =
      (φ.f i j).val ⬝
        (Y.complex.X.X j).web.dotMat P ((Y.complex.X.X j).web.next ((Y.complex.X.X j).web.out c)) :=
  ⟨FoamCat.dotMat_bdOut _ _ (φ.f i j) c, FoamCat.dotMat_bdIn _ _ (φ.f i j) c⟩

/-- Boundary dots slide through every morphism in `SupportedCat` (hence through every entry of
`Diagram.Match.pullback`, `gradePart`, and `FilteredComparison`). -/
theorem supportedCat_dotMat_bd {C : Type} (X Y : SupportedCat P k C) (f : X ⟶ Y) (c : C) :
    X.web.dotMat P (X.web.out c) ⬝ f.val = f.val ⬝ Y.web.dotMat P (Y.web.out c) ∧
    X.web.dotMat P (X.web.next (X.web.out c)) ⬝ f.val =
      f.val ⬝ Y.web.dotMat P (Y.web.next (Y.web.out c)) :=
  ⟨f.property.dotMat_bdOut P c, f.property.dotMat_bdIn P c⟩

/-- Boundary dots slide through every entry of a `Diagram.Match.pullback` matrix. -/
theorem pullback_dotMat_bd {C : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y') (g : X'.complex.X ⟶ Y'.complex.X)
    (i : X.complex.X.ι) (j : Y.complex.X.ι) (c : C) :
    (X.complex.X.X i).web.dotMat P ((X.complex.X.X i).web.out c) ⬝ (m.pullback l g i j).val =
      (m.pullback l g i j).val ⬝ (Y.complex.X.X j).web.dotMat P ((Y.complex.X.X j).web.out c) ∧
    (X.complex.X.X i).web.dotMat P ((X.complex.X.X i).web.next ((X.complex.X.X i).web.out c)) ⬝
        (m.pullback l g i j).val =
      (m.pullback l g i j).val ⬝
        (Y.complex.X.X j).web.dotMat P ((Y.complex.X.X j).web.next ((Y.complex.X.X j).web.out c)) :=
  supportedCat_dotMat_bd _ _ (m.pullback l g i j) c

/-- Boundary dots slide through every entry of `gradePart dM dN f` in `SupportedCat`. -/
theorem gradePart_dotMat_bd {C : Type} {M N : Mat_ (SupportedCat P k C)}
    (dM : M.ι → ℤ) (dN : N.ι → ℤ) (f : M ⟶ N) (i : M.ι) (j : N.ι) (c : C) :
    (M.X i).web.dotMat P ((M.X i).web.out c) ⬝ (gradePart dM dN f i j).val =
      (gradePart dM dN f i j).val ⬝ (N.X j).web.dotMat P ((N.X j).web.out c) ∧
    (M.X i).web.dotMat P ((M.X i).web.next ((M.X i).web.out c)) ⬝ (gradePart dM dN f i j).val =
      (gradePart dM dN f i j).val ⬝ (N.X j).web.dotMat P ((N.X j).web.next ((N.X j).web.out c)) :=
  supportedCat_dotMat_bd _ _ (gradePart dM dN f i j) c

/-- Boundary dots slide through every entry of a placed R1 end-clip map (linking `DotTransport`
with `R1Clips`). -/
theorem r1_clip_dotMat_bd {C D : Type} {X Y : Diagram P k C}
    (e : ReidemeisterEvent X Y) (H : DiagramContext P k C D)
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι) (d : D) :
    ((H.plug X).complex.X.X i).web.dotMat P (((H.plug X).complex.X.X i).web.out d) ⬝
        ((H.map e.map).f i j).val =
      ((H.map e.map).f i j).val ⬝
        ((H.plug Y).complex.X.X j).web.dotMat P (((H.plug Y).complex.X.X j).web.out d) ∧
    ((H.plug X).complex.X.X i).web.dotMat P
        (((H.plug X).complex.X.X i).web.next (((H.plug X).complex.X.X i).web.out d)) ⬝
        ((H.map e.map).f i j).val =
      ((H.map e.map).f i j).val ⬝
        ((H.plug Y).complex.X.X j).web.dotMat P
          (((H.plug Y).complex.X.X j).web.next (((H.plug Y).complex.X.X j).web.out d)) :=
  cxMap_entry_dotMat_bd (H.map e.map) i j d

/-- Boundary dots slide through every entry of the bottom RII cancellation equivalence
`bottomCancel` (linking `DotTransport` with `BottomCancel`). -/
theorem bottomCancel_dotMat_bd {C B B' : Type} [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
    (W : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    (i : (aroundStack (P := P) (k := k) s e (closedStrand e') p W).complex.X.ι)
    (j : (beside e' (.close (closedCuts e') (padded (P := P) (k := k) s e W))).complex.X.ι)
    (d : B) :
    let h := bottomCancel s e e' o p W hc hb
    ((aroundStack s e (closedStrand e') p W).complex.X.X i).web.dotMat P
        (((aroundStack s e (closedStrand e') p W).complex.X.X i).web.out d) ⬝
        (h.hom.f i j).val =
      (h.hom.f i j).val ⬝
        ((beside e' (.close (closedCuts e') (padded s e W))).complex.X.X j).web.dotMat P
          (((beside e' (.close (closedCuts e') (padded s e W))).complex.X.X j).web.out d) ∧
    ((beside e' (.close (closedCuts e') (padded s e W))).complex.X.X j).web.dotMat P
        (((beside e' (.close (closedCuts e') (padded s e W))).complex.X.X j).web.out d) ⬝
        (h.inv.f j i).val =
      (h.inv.f j i).val ⬝
        ((aroundStack s e (closedStrand e') p W).complex.X.X i).web.dotMat P
          (((aroundStack s e (closedStrand e') p W).complex.X.X i).web.out d) :=
  ⟨(cxMap_entry_dotMat_bd (bottomCancel s e e' o p W hc hb).hom i j d).1,
   (cxMap_entry_dotMat_bd (bottomCancel s e e' o p W hc hb).inv j i d).1⟩

/-- Boundary dots slide through both the front and back comparison matrices of every placed RIII
`FilteredComparison` (linking `DotTransport` with `PlacedComparison` and `PlacedR3`). -/
theorem placedComparison_dotMat_bd {D : Type} {r : Bool} {n j : ℕ}
    {H H' : DiagramContext P k (Fin 3) D} {h : H.Match H'}
    {u : H.SpectatorState → Fin (2 * n + 1) → Bool} {a b : H.SpectatorState → ℤ}
    (C : PlacedR3ChainCertificate (P := P) (k := k) r n j H H' h u a b)
    (i : (placedObj H false true true r).ι) (l : (placedObj H true r true true).ι) (d : D) :
    ((placedObj H false true true r).X i).web.dotMat P
        (((placedObj H false true true r).X i).web.out d) ⬝ (C.comparison.front i l).val =
      (C.comparison.front i l).val ⬝
        ((placedObj H true r true true).X l).web.dotMat P
          (((placedObj H true r true true).X l).web.out d) ∧
    ((placedObj H false true true r).X i).web.dotMat P
        (((placedObj H false true true r).X i).web.out d) ⬝ (C.comparison.back i l).val =
      (C.comparison.back i l).val ⬝
        ((placedObj H true r true true).X l).web.dotMat P
          (((placedObj H true r true true).X l).web.out d) :=
  ⟨(supportedCat_dotMat_bd _ _ (C.comparison.front i l) d).1,
   (supportedCat_dotMat_bd _ _ (C.comparison.back i l) d).1⟩

/-- Unified sweep dot-transport & saddle/cup commutation package for a web `W` with marked arc `a`
and arbitrary foam morphism `f : X ⟶ Y` (linking `DotTransport`, `OrientationDictionary`, and
the R1/R2/R3 foam maps). -/
structure SweepDotTransportPackage {C E : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (a b : E) (X Y : FoamCat P k C) (f : X ⟶ Y) where
  /-- Left saddle kernel for the shaded dot difference. -/
  left_saddle_kernel : (W.dotMat P b - W.dotMat P a) ⬝ W.saddleMat P a b = 0
  /-- Right saddle kernel for the shaded dot difference. -/
  right_saddle_kernel : W.saddleMat P a b ⬝ (W.dotMat P b - W.dotMat P a) = 0
  /-- Power saddle kernel for all `n : ℕ`. -/
  pow_saddle_kernel : ∀ n : ℕ, (W.dotMat P b ^ n - W.dotMat P a ^ n) ⬝ W.saddleMat P a b = 0
  /-- Decorated cup saddle kernel equation. -/
  cup_saddle_kernel :
    (W.birthMat P ⬝ (W.addCircle.dotMat P none - W.addCircle.dotMat P (some a))) ⬝
      W.addCircle.saddleMat P (some a) none = 0
  /-- Decorated cap saddle kernel equation. -/
  saddle_cap_kernel :
    W.addCircle.saddleMat P (some a) none ⬝
      ((W.addCircle.dotMat P none - W.addCircle.dotMat P (some a)) ⬝ W.deathMat P) = 0
  /-- Surviving cup/decorated-cap `+W.proj` normalization. -/
  cup_cap_norm :
    W.birthMat P ⬝ ((W.addCircle.dotMat P none - W.addCircle.dotMat P (some a)) ⬝
      W.deathMat P) = W.proj
  /-- Outgoing boundary dot transport through `f` (all powers `n`). -/
  bdOut_transport : ∀ (c : C) (n : ℕ),
    X.web.dotMat P (X.web.out c) ^ n ⬝ f.val = f.val ⬝ Y.web.dotMat P (Y.web.out c) ^ n
  /-- Incoming boundary dot transport through `f` (all powers `n`). -/
  bdIn_transport : ∀ (c : C) (n : ℕ),
    X.web.dotMat P (X.web.next (X.web.out c)) ^ n ⬝ f.val =
      f.val ⬝ Y.web.dotMat P (Y.web.next (Y.web.out c)) ^ n

/-- Canonical construction of `SweepDotTransportPackage` for any web `W`, arcs `a b`, and foam
morphism `f : X ⟶ Y`. -/
theorem sweepDotTransportPackage {C E : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (a b : E) {X Y : FoamCat P k C} (f : X ⟶ Y) :
    SweepDotTransportPackage (P := P) (k := k) W a b X Y f where
  left_saddle_kernel := Web.dotMat_sub_mul_saddleMat P W W a b
  right_saddle_kernel := Web.saddleMat_mul_dotMat_sub P W W a b
  pow_saddle_kernel := dotMat_pow_sub_mul_saddleMat P W W a b
  cup_saddle_kernel := Web.decoratedCup_saddleMat P W a
  saddle_cap_kernel := Web.saddleMat_decoratedCap P W a
  cup_cap_norm := Web.cup_shadedDecoratedCap P W a
  bdOut_transport := foam_dotMat_bdOut_pow X Y f
  bdIn_transport := foam_dotMat_bdIn_pow X Y f

end BoundaryDotLinks

end DotTransportAndLinks

/-!
### Section 5: Master Unifying Sweep-Around Chain-Recut Theorems
-/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- **Master Theorem 1 (Closed Braid Sweep & Bottom RII Cancellation)**:
For every `(m + 1)`-strand braid word `β` and alternating orientation `o`, the closed-braid sweep
simultaneously satisfies:
1. MWW Corollary 3.14 front/back `SweepAgreement`,
2. preservation of the first `m + 1` closing-crossing turnbacks by both `frontSweep` and
   `backSweep` (with matching exterior states across `closingMatch`),
3. exact front/back external-degree negation above and below the braid,
4. bilateral signed-transpose cancellation (`bottomSweep_sign` + involutive `restSign`) for both
   front and back bottom RII sweeps, and
5. concrete bottom removal homotopy equivalences `bottomRemovals` and `bottomRemovalsBack`. -/
theorem sweepChainRecut_closedBraid_master {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    SweepAgreement (closedMatch (P := P) (k := k) o (wordAbove β))
        (closedMatch o (wordBelow β)) (frontSweep o β) (backSweep o β)
        (closedWeight o (wordAbove β)) (closedWeight o (wordBelow β)) ∧
      Preserves
        (fun i => exteriorState (P := P) (k := k) o (m + 1) true
          ((closing o (m + 1) true).spectatorState _ i))
        (fun i => exteriorState o (m + 1) true ((closing o (m + 1) true).spectatorState _ i))
        (frontSweep o β).f ∧
      Preserves
        (fun i => exteriorState (P := P) (k := k) o (m + 1) false
          ((closing o (m + 1) false).spectatorState _ i))
        (fun i => exteriorState o (m + 1) false ((closing o (m + 1) false).spectatorState _ i))
        (backSweep o β).f ∧
      (∀ i, (closedWeight (P := P) (k := k) o (wordAbove β) i).1 =
        -(closedWeight o (wordAbove β) i).2.1) ∧
      (∀ (p : Bool),
        TransposeSign
          (bottomSweep (P := P) (k := k) p m (alternatingSides o) (alternatingSides_succ o)
            (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).hom.f
          (bottomSweep p m (alternatingSides o) (alternatingSides_succ o)
            (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).inv.f
          (fun i => restSign p (m + 1) (alternatingSides o) i.2)) ∧
      (∀ (p : Bool)
        (r : (bottomRest (P := P) (k := k) p (m + 1) (alternatingSides o)).complex.X.ι),
        (restSign p (m + 1) (alternatingSides o) r : R) *
          restSign p (m + 1) (alternatingSides o) r = 1) := by
  let C := closedBraidSweepPackage (P := P) (k := k) o β
  let B := bottomSweepCancellationPackage (P := P) (k := k) o β
  refine ⟨C.agreement, C.front_preserves, C.back_preserves, C.above_balance, ?_,
    B.restSign_involutive⟩
  intro p
  cases p
  · exact B.frontSweep_sign
  · exact B.backSweep_sign

/-- **Master Theorem 2 (Placed RIII Chain Equations, Twelve-Coefficient Comparison, R1 Sandwich &
Boundary Dot Transport)**:
Given matched exteriors `h : H.Match H'`, active crossing index `j < 2 * n`, and any pair of placed
R1 end clips `(e₁, e₂)`, the canonical `uprightMaps r` RIII passages simultaneously yield:
1. a 20-generator solution of all normalized RIII chain equations,
2. the twelve-coefficient placed entry phase comparison in equal external degree,
3. the `FilteredComparison` agreeing on all equal-degree endpoints,
4. R1 degree-zero sandwich reduction for any middle matrix between `e₁` and `e₂`, and
5. boundary dot transport through both the placed RIII comparison maps and both R1 end clips. -/
theorem sweepChainRecut_r3_r2_r1_bridge {C₁ C₂ D : Type} (r : Bool) (n j : ℕ)
    {H H' : DiagramContext P k (Fin 3) D} (h : H.Match H')
    (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ)
    {X₀ X₁ : Diagram P k C₁} {Y₀ Y₁ : Diagram P k C₂}
    (e₁ : ReidemeisterEvent X₀ X₁) (he₁ : e₁.IsR1) (K₁ : DiagramContext P k C₁ D)
    (e₂ : ReidemeisterEvent Y₀ Y₁) (he₂ : e₂.IsR1) (K₂ : DiagramContext P k C₂ D) :
    let cert := uprightPlacedR3Certificate (P := P) (k := k) r n j h hj u a b
    (∀ backFlag (i l : ResolvedState) bRes,
      chainEquation (pigmentHom P) r (fun t => algebraMap k R (cert.coeffs t))
        backFlag i.val l.val bRes = 0) ∧
    (∀ (i : (placedObj H false true true r).ι) (l : (placedObj H true r true true).ι),
      placedDegree a false true true r true true r i =
        placedDegree a true r true true r true true l →
      placedDegree b false true true r false false r i =
        placedDegree b true r true true r false false l →
      cert.comparison.front i l = cert.comparison.back i l) ∧
    (∀ (m : (K₁.plug X₁).complex.X ⟶ (K₂.plug Y₀).complex.X),
      ((K₁.map e₁.map).f ≫ m) ≫ (K₂.map e₂.map).f =
        ((K₁.map e₁.map).f ≫
          gradePart (K₁.externalDegree X₁) (K₂.externalDegree Y₀) m) ≫ (K₂.map e₂.map).f) ∧
    (∀ (i : (placedObj H false true true r).ι) (l : (placedObj H true r true true).ι) (d : D),
      ((placedObj H false true true r).X i).web.dotMat P
          (((placedObj H false true true r).X i).web.out d) ⬝ (cert.comparison.front i l).val =
        (cert.comparison.front i l).val ⬝
          ((placedObj H true r true true).X l).web.dotMat P
            (((placedObj H true r true true).X l).web.out d) ∧
      ((placedObj H false true true r).X i).web.dotMat P
          (((placedObj H false true true r).X i).web.out d) ⬝ (cert.comparison.back i l).val =
        (cert.comparison.back i l).val ⬝
          ((placedObj H true r true true).X l).web.dotMat P
            (((placedObj H true r true true).X l).web.out d)) := by
  intro cert
  refine ⟨cert.chain_zero, ?_, r1_sandwich_gradePart e₁ he₁ K₁ e₂ he₂ K₂,
    fun i l d => placedComparison_dotMat_bd cert i l d⟩
  intro i l hf hb
  exact cert.comparison.entry_eq i l hf hb

/-- **Master Theorem 3 (Orientation Dictionary, Shaded Dot Transport & Sign Obstructions)**:
Over any nontrivial ring `R` with `Invertible (2 : R)`, for any web `W`, arcs `a b`, normal charts
`(strand, circle)` with negative strand area and positive circle area, and any foam morphism
`f : X ⟶ Y`, all of the following hold simultaneously:
1. double orientation-reversing chart change preserves `PlanarNormalChart.convention`,
2. `DotConvention.dualValue` is involutive,
3. `r1DotDecoration P strand.convention circle.convention a` satisfies both the bilateral saddle
   kernel equations and `+W.proj` sphere normalization,
4. the naive ordinary sum `X + Y` violates both saddle kernel tests and uncompensated circle-dot
   dualization violates `+W.proj` sphere normalization, and
5. every power of an outgoing or incoming boundary dot slides through `f`. -/
theorem sweepChainRecut_orientation_dot_master [Nontrivial R] {C E : Type}
    [Fintype E] [DecidableEq E]
    (W : Web C E) (a b : E) (strand circle : PlanarNormalChart)
    (hs : normalArea strand.tangent strand.white < 0)
    (hc : 0 < normalArea circle.tangent circle.white)
    {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (∀ (q : PlanarNormalChart) (A B : PlaneChange) (hA : A.det < 0) (hB : B.det < 0),
      (q.map (planeChangeComp A B)
        (ne_of_gt (by rw [planeChangeComp_det]; exact mul_pos_of_neg_of_neg hA hB))).convention =
        q.convention) ∧
    (∀ (h x : R), DotConvention.dualValue h (DotConvention.dualValue h x) = x) ∧
    (W.birthMat P ⬝ (W.r1DotDecoration P strand.convention circle.convention a ⬝
        W.addCircle.saddleMat P (some a) none) = 0 ∧
      W.birthMat P ⬝ (W.r1DotDecoration P strand.convention circle.convention a ⬝
        W.deathMat P) = W.proj) ∧
    ((W.dotMat P a + W.dotMat P b) ⬝ W.saddleMat P a b ≠ 0 ∧
      W.birthMat P ⬝ ((W.addCircle.dotMat P (some a) + W.addCircle.dotMat P none) ⬝
        W.addCircle.saddleMat P (some a) none) ≠ 0 ∧
      W.birthMat P ⬝ (W.addCircle.conventionDotMat P .dual none ⬝ W.deathMat P) ≠ W.proj) ∧
    (∀ (c : C) (n : ℕ),
      X.web.dotMat P (X.web.out c) ^ n ⬝ f.val = f.val ⬝ Y.web.dotMat P (Y.web.out c) ^ n ∧
      X.web.dotMat P (X.web.next (X.web.out c)) ^ n ⬝ f.val =
        f.val ⬝ Y.web.dotMat P (Y.web.next (Y.web.out c)) ^ n) := by
  let O := orientationDictionaryPackage P W a strand circle hs hc
  let D := sweepDotTransportPackage (P := P) (k := k) W a b f
  exact ⟨convention_map_comp_neg_neg, O.dual_involution, O.r1_tests,
    dotTransport_sign_obstructions P W a b,
    fun c n => ⟨D.bdOut_transport c n, D.bdIn_transport c n⟩⟩

/-- Top-level master certificate structure assembling all four pillars of the sweep-around
chain-level recut formalization across all fifteen leaf modules. -/
structure SweepChainRecutCertificate
    (Event : {C : Type} → Diagram P k C → Diagram P k C → Type*)
    (m : ℕ) (o : Bool) (β : List (Fin (m + 1) × Bool))
    {D : Type} (r : Bool) (n j : ℕ)
    (H H' : DiagramContext P k (Fin 3) D) (h : H.Match H')
    (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ)
    {C E : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (arc₁ arc₂ : E) (strand circle : PlanarNormalChart)
    (X Y : FoamCat P k C) (f : X ⟶ Y) where
  /-- Pillar 1a: Transfer-pair algebraic reduction & conjugacy certificate. -/
  transfer : TransferPairCertificate (P := P) (k := k) Event
  /-- Pillar 1b: Closed-braid sweep agreement & exterior preservation package. -/
  closedBraid : ClosedBraidSweepPackage (P := P) (k := k) (m + 1) o β
  /-- Pillar 1c: Bottom RII cancellation & signed-transpose package. -/
  bottomCancel : BottomSweepCancellationPackage (P := P) (k := k) m o β
  /-- Pillar 2: Placed RIII filtered chain-equation & 12-coefficient certificate. -/
  placedR3 : PlacedR3ChainCertificate (P := P) (k := k) r n j H H' h u a b
  /-- Pillar 3: Orientation dictionary & R1 normal-chart package. -/
  orientation : OrientationDictionaryPackage P W arc₁ strand circle
  /-- Pillar 4: Sweep dot-transport & saddle/cup commutation package. -/
  dotTransport : SweepDotTransportPackage (P := P) (k := k) W arc₁ arc₂ X Y f

/-- Canonical constructor for `SweepChainRecutCertificate` given a `TransferPairCertificate`,
a braid word `β`, matched RIII exteriors, normal charts `(strand, circle)`, and a foam `f`. -/
def sweepChainRecutCertificate
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (T : TransferPairCertificate (P := P) (k := k) Event)
    {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool))
    {D : Type} (r : Bool) (n j : ℕ)
    {H H' : DiagramContext P k (Fin 3) D} (h : H.Match H') (hj : j < 2 * n)
    (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (a b : H.SpectatorState → ℤ)
    {C E : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (arc₁ arc₂ : E) (strand circle : PlanarNormalChart)
    (hs : normalArea strand.tangent strand.white < 0)
    (hc : 0 < normalArea circle.tangent circle.white)
    {X Y : FoamCat P k C} (f : X ⟶ Y) :
    SweepChainRecutCertificate (P := P) (k := k) Event m o β r n j H H' h u a b
      W arc₁ arc₂ strand circle X Y f where
  transfer := T
  closedBraid := closedBraidSweepPackage o β
  bottomCancel := bottomSweepCancellationPackage o β
  placedR3 := uprightPlacedR3Certificate r n j h hj u a b
  orientation := orientationDictionaryPackage P W arc₁ strand circle hs hc
  dotTransport := sweepDotTransportPackage W arc₁ arc₂ f

/-- **Top-Level Unifying Master Theorem (`sweepChainRecut_full_assembly`)**:
Every `SweepChainRecutCertificate` simultaneously delivers:
1. the exact `+1` spherical `TransferPair.IdentityLaw`,
2. closed-braid `SweepAgreement` and exact front/back external-degree balance,
3. involutive `restSign` bottom RII signed-transpose cancellation,
4. placed RIII equal-grade front/back matrix equality and chain-equation vanishing,
5. R1 normal-chart saddle kernel and `+W.proj` sphere normalization, and
6. outgoing/incoming boundary dot transport and power saddle-kernel annihilation. -/
theorem sweepChainRecut_full_assembly
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    {m : ℕ} {o : Bool} {β : List (Fin (m + 1) × Bool)}
    {D : Type} {r : Bool} {n j : ℕ}
    {H H' : DiagramContext P k (Fin 3) D} {h : H.Match H'}
    {u : H.SpectatorState → Fin (2 * n + 1) → Bool} {a b : H.SpectatorState → ℤ}
    {C E : Type} [Fintype E] [DecidableEq E]
    {W : Web C E} {arc₁ arc₂ : E} {strand circle : PlanarNormalChart}
    {X Y : FoamCat P k C} {f : X ⟶ Y}
    (cert : SweepChainRecutCertificate (P := P) (k := k) Event m o β r n j H H' h u a b
      W arc₁ arc₂ strand circle X Y f) :
    cert.transfer.pair.IdentityLaw cert.transfer.eventMap ∧
    SweepAgreement (closedMatch (P := P) (k := k) o (wordAbove β))
      (closedMatch o (wordBelow β)) (frontSweep o β) (backSweep o β)
      (closedWeight o (wordAbove β)) (closedWeight o (wordBelow β)) ∧
    (∀ (p : Bool)
      (st : (bottomRest (P := P) (k := k) p (m + 1) (alternatingSides o)).complex.X.ι),
      (restSign p (m + 1) (alternatingSides o) st : R) *
        restSign p (m + 1) (alternatingSides o) st = 1) ∧
    (∀ (i : (placedObj H false true true r).ι) (l : (placedObj H true r true true).ι),
      placedDegree a false true true r true true r i =
        placedDegree a true r true true r true true l →
      placedDegree b false true true r false false r i =
        placedDegree b true r true true r false false l →
      cert.placedR3.comparison.front i l = cert.placedR3.comparison.back i l) ∧
    (W.birthMat P ⬝ (W.r1DotDecoration P strand.convention circle.convention arc₁ ⬝
        W.addCircle.saddleMat P (some arc₁) none) = 0 ∧
      W.birthMat P ⬝ (W.r1DotDecoration P strand.convention circle.convention arc₁ ⬝
        W.deathMat P) = W.proj) ∧
    (∀ (c : C) (q : ℕ),
      X.web.dotMat P (X.web.out c) ^ q ⬝ f.val = f.val ⬝ Y.web.dotMat P (Y.web.out c) ^ q ∧
      (W.dotMat P arc₂ ^ q - W.dotMat P arc₁ ^ q) ⬝ W.saddleMat P arc₁ arc₂ = 0) :=
  ⟨cert.transfer.identityLaw,
   cert.closedBraid.agreement,
   cert.bottomCancel.restSign_involutive,
   fun i l hf hb => cert.placedR3.comparison.entry_eq i l hf hb,
   cert.orientation.r1_tests,
   fun c q => ⟨cert.dotTransport.bdOut_transport c q, cert.dotTransport.pow_saddle_kernel q⟩⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.SweepAround.SweepChainRecutAssembly
