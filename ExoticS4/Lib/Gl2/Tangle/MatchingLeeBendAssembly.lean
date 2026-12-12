/-
Unified matching-model, Lee-splitting, and arc-bend homology assembly bridging all 15 pure
matching, Lee, and bend leaves: matching lattice & generator spanning, homogeneous fibre and
normalized decoder, single-crossing dg comparison and quantum-graded transfer, Lee specialization
and split-closure Künneth factorization, and matching/reduced/arc bend homology
(Paper F l.1191–1232, 1272–1283, 1294–1306, 1334–1354, 1383).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingLattice
public import ExoticS4.Lib.Gl2.Tangle.MatchingGenerators
public import ExoticS4.Lib.Gl2.Tangle.MatchingSpanning
public import ExoticS4.Lib.Gl2.Tangle.MatchingFibre
public import ExoticS4.Lib.Gl2.Tangle.MatchingDecoder
public import ExoticS4.Lib.Gl2.Tangle.MatchingSingle
public import ExoticS4.Lib.Gl2.Tangle.MatchingDG
public import ExoticS4.Lib.Gl2.Tangle.MatchingTransfer
public import ExoticS4.Lib.Gl2.Tangle.MatchingLee
public import ExoticS4.Lib.Gl2.Tangle.MatchingSplit
public import ExoticS4.Lib.Gl2.Tangle.LeeStates
public import ExoticS4.Lib.Gl2.Tangle.MatchingBend
public import ExoticS4.Lib.Gl2.Tangle.ReducedBend
public import ExoticS4.Lib.Gl2.Tangle.MatchingBendHomology
public import ExoticS4.Lib.Gl2.Tangle.ArcBend

/-!
# Unified Matching–Lee–Bend Assembly

This module bridges all fifteen pure matching, Lee, and bend leaves under
`ExoticS4.Lib.Gl2.Tangle.*` into four interlocking packages and a top-level master assembly:

1. **Section 1 — Matching Lattice, Generators, Spanning & Fibre Decoder Package**
   (`MatchingLattice`, `MatchingGenerators`, `MatchingSpanning`, `MatchingFibre`,
   `MatchingDecoder`):
   Establishes degree-bounds, multiplicative closure, and explicit generator realizations on the
   homogeneous matching lattice; proves exactness of the `T`-relation and injectivity/surjectivity
   of the normalized matching decoder; computes exact graded `finrank` formulas (including the
   noncrossing `arcRank` formula) for reduced matching foam Hom modules; and bundles them in
   `MatchingLatticeFibreDecoderPackage`.

2. **Section 2 — Single-Crossing Matching DG & Transfer Package**
   (`MatchingSingle`, `MatchingDG`, `MatchingTransfer`):
   Unifies single-matching complexes, strict inverse dg-equivalences (`toArcDG` / `fromArcDG`,
   family and noncrossing restrictions), linearity of `matchingDG` and `matchingDGOn`, explicit
   inverse functors for `TotalMatching ≌ Arc₀`, and homological perturbation / quantum-graded
   derived-end transfer (`noNegHom`, negative cohomology vanishing, zero-class detection, and
   recursive prefix lifting in the transformation tower); bundled in
   `MatchingSingleDGTransferPackage`.

3. **Section 3 — Lee States, Matching Lee Algebra & Splitting Package**
   (`MatchingLee`, `MatchingSplit`, `LeeStates`):
   Establishes pigment specialization functoriality and exact `↔` Lee homotopy detection
   (lifting to both equivariant and reduced `T = 0` homotopies), polynomial-coordinate tensor
   factorization and degree additivity on split closures `sumArc`, canonical `2^c` rank formulas
   for the Lee state basis, and the Künneth naturality square intertwining `FoamCat.leeStates`
   with `Pigments.leeSplit`; bundled in `LeeStatesSplittingPackage`.

4. **Section 4 — Matching Bend, Reduced Bend, Bend Homology & Arc Bend Package**
   (`MatchingBend`, `ReducedBend`, `MatchingBendHomology`, `ArcBend`):
   Proves specialization coherence between the integral bend `bendFoam` and the unfiltered Lee
   bend `bendEntry`, Lee-bend homotopy detection, exact graded ranks of reduced rounded state
   spaces, bigraded `Hdeg` equivalences and `h ≠ 0` vanishing for `matchingBendHomology` and
   `arcBendHomology`, composite transfer-then-bend homology equivalences for arbitrary reduced
   complexes, and `arcRank` formulas for `Gl2DiskTheory.arcBendToDiagram` and
   `FunctorialGl2Theory.ofArcBend`; bundled in `MatchingReducedArcBendPackage`.

5. **Section 5 — Master Matching–Lee–Bend Unifying Assembly**:
   Proves cross-package coherence theorems (full lattice–arc–bend diamond, DG–transfer–bend–Lee
   pipeline, split-closure Lee–rank–bend coherence, and noncrossing disk–foam–link bridge) and
   assembles all four packages into `MatchingLeeBendAssemblyPackage`.

References: Paper F, Sections 2.2–2.4 (l.1191–1232, 1272–1283, 1294–1306, 1334–1354, 1383).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MatchingLeeBendAssembly

open CategoryTheory Equiv DirectSum TensorProduct Polynomial
open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.MatchingModel ExoticS4.Gl2.Tangle.Web
open ExoticS4.Movie

/-! ## Section 1: Matching Lattice, Generators, Spanning & Fibre Decoder Package -/

section LatticeGeneratorsSpanningFibreDecoder

variable {E : Type} [Fintype E] [DecidableEq E]
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

/-! ### 1.1 Undotted degree, generator membership, and vanishing bounds -/

omit [DecidableEq E] [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The undotted degree of a relative permutation equals `|E| - c(a, b)`. -/
theorem undottedDegree_eq_card_sub_circles (a b : Arc P k E) :
    undottedDegree (b.perm⁻¹ * a.perm) = (Fintype.card E : ℤ) - Arc₀.circles a b := by
  classical
  simp only [undottedDegree, TauCeti.orbitCount_def, Nat.card_eq_fintype_card, Arc₀.circles]

omit [DecidableEq E] in
/-- Every permutation has at most `|E|` cycles, so `undottedDegree` is nonnegative. -/
theorem undottedDegree_nonneg (π : Perm E) : 0 ≤ undottedDegree π := by
  classical
  have hle : TauCeti.orbitCount π ≤ Fintype.card E := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective (Quotient.mk (Perm.SameCycle.setoid π))
      Quotient.mk_surjective
  simp only [undottedDegree]
  omega

omit [DecidableEq E] in
/-- A permutation has undotted degree `0` if and only if it is the identity. -/
theorem undottedDegree_eq_zero_iff (π : Perm E) : undottedDegree π = 0 ↔ π = 1 := by
  classical
  constructor
  · intro h
    have hcard : Fintype.card (Quotient (Perm.SameCycle.setoid π)) = Fintype.card E := by
      simp only [undottedDegree, TauCeti.orbitCount_def, Nat.card_eq_fintype_card] at h
      omega
    have hinj : Function.Injective (Quotient.mk (Perm.SameCycle.setoid π)) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨Quotient.mk_surjective, hcard.symm⟩ |>.1
    ext x
    apply hinj
    exact Quotient.sound (show π.SameCycle (π x) x from ⟨-1, by simp⟩)
  · rintro rfl
    exact undottedDegree_one

omit [DecidableEq E] in
/-- Inverting a permutation preserves its undotted degree. -/
theorem undottedDegree_inv (π : Perm E) : undottedDegree π⁻¹ = undottedDegree π := by
  classical
  have hcard : TauCeti.orbitCount π⁻¹ = TauCeti.orbitCount π := by
    rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective
      (Quotient.lift (Quotient.mk (Perm.SameCycle.setoid π)) fun x y h =>
        Quotient.sound (by
          obtain ⟨m, hm⟩ := h
          exact ⟨-m, by simpa [zpow_neg, inv_zpow] using hm⟩))
      ⟨?_, ?_⟩
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with
      | _ x =>
        induction q₂ using Quotient.inductionOn with
        | _ y =>
          obtain ⟨m, hm⟩ := Quotient.exact h
          exact Quotient.sound ⟨-m, by simpa [zpow_neg, inv_zpow] using hm⟩
    · intro q
      induction q using Quotient.inductionOn with
      | _ x => exact ⟨Quotient.mk _ x, rfl⟩
  simp only [undottedDegree, hcard]

/-- A transposition has undotted degree `1`. -/
theorem undottedDegree_swap {p q : E} (hpq : p ≠ q) :
    undottedDegree (swap p q) = 1 := by
  have h1 := TauCeti.orbitCount_swap_mul_of_sameCycle hpq
    (show (swap p q).SameCycle p q from ⟨1, by simp⟩)
  have hmul : swap p q * swap p q = (1 : Perm E) := swap_mul_self p q
  rw [hmul, TauCeti.orbitCount_one, Nat.card_eq_fintype_card] at h1
  simp only [undottedDegree]
  omega

omit [DecidableEq E] [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The circle count `Arc₀.circles` is symmetric in the two arc endpoints. -/
theorem circles_symm (a b : Arc P k E) : Arc₀.circles a b = Arc₀.circles b a := by
  have h1 := undottedDegree_eq_card_sub_circles P a b
  have h2 := undottedDegree_eq_card_sub_circles P b a
  have hinv : (a.perm⁻¹ * b.perm)⁻¹ = b.perm⁻¹ * a.perm := by
    simp [mul_inv_rev]
  have heq : undottedDegree (a.perm⁻¹ * b.perm) = undottedDegree (b.perm⁻¹ * a.perm) := by
    rw [← hinv, undottedDegree_inv]
  omega

omit [DecidableEq E] in
/-- The arc identity `P.lam 1` lies in `arcDegree P a a 0`. -/
theorem lam_one_mem_arcDegree (a : Arc P k E) :
    P.lam (1 : Perm E) ∈ arcDegree P a a 0 := by
  classical
  have h := decode_mem_arcDegree P a a 0 (IsFoam.id (P := P) (k := k) (web a.perm))
  rwa [decode_identity] at h

omit [DecidableEq E] in
/-- A single dot `P.lam 1 * P.dot p` lies in `arcDegree P a a 2`. -/
theorem dot_mem_arcDegree (a : Arc P k E) (p : E) :
    P.lam (1 : Perm E) * P.dot p ∈ arcDegree P a a 2 := by
  classical
  have h := decode_mem_arcDegree P a a 2 (IsFoam.dot (P := P) (k := k) (web a.perm) p)
  rw [← encode_dot (k := k) P a.perm p, decode_encode] at h
  exact h

/-- A transposition generator `P.lam (swap p q)` lies in `arcDegree P a b 1` when
`b.perm⁻¹ * a.perm = swap p q`. -/
theorem swap_mem_arcDegree {a b : Arc P k E} {p q : E} (hpq : p ≠ q)
    (hrel : b.perm⁻¹ * a.perm = swap p q) :
    P.lam (swap p q) ∈ arcDegree P a b 1 := by
  have hf := isFoam_undotted_between P a b
  rw [hrel, undottedDegree_swap hpq] at hf
  have hd := decode_mem_arcDegree P a b 1 hf
  rwa [decode_encode] at hd

omit [DecidableEq E] in
/-- Every undotted generator `P.lam (b⁻¹ a)` lies in `arcDegree` at its exact undotted degree. -/
theorem undotted_mem_arcDegree (a b : Arc P k E) :
    P.lam (b.perm⁻¹ * a.perm) ∈ arcDegree P a b (undottedDegree (b.perm⁻¹ * a.perm)) := by
  classical
  have hd := decode_mem_arcDegree P a b _ (isFoam_undotted_between P a b)
  rwa [decode_encode] at hd

omit [DecidableEq E] in
/-- Every monomial `P.lam (b⁻¹ a) * (P.tee ^ j * ∏ dot)` lies in `arcDegree` at its degree. -/
theorem monomial_mem_arcDegree (a b : Arc P k E) (l : List E) (j : ℕ) :
    P.lam (b.perm⁻¹ * a.perm) * (P.tee ^ j * (l.map P.dot).prod) ∈
      arcDegree P a b (undottedDegree (b.perm⁻¹ * a.perm) + 2 * (l.length + 2 * j)) := by
  classical
  have hd := decode_mem_arcDegree P a b _ (isFoam_monomial P a b l j)
  rwa [decode_encode] at hd

omit [DecidableEq E] in
/-- Weighted arc multiplication preserves `arcDegree` and adds quantum degrees, uniting
`MatchingGenerators`, `MatchingSpanning`, and `MatchingDecoder`. -/
theorem arcDegree_mul_theta_mem {a b c : Arc P k E} {d₁ d₂ : ℤ} {f g : ColFun E R}
    (hf : f ∈ arcDegree P a b d₁) (hg : g ∈ arcDegree P b c d₂) :
    f * g * P.theta ∈ arcDegree P a c (d₁ + d₂) := by
  classical
  let F := arcToFoam P a b d₁ ⟨f, hf⟩
  let G := arcToFoam P b c d₂ ⟨g, hg⟩
  have hcomp : IsFoam P k (web a.perm) (web c.perm) (d₁ + d₂) (F.val ⬝ G.val) :=
    F.property.comp G.property
  have hd := decode_mem_arcDegree P a c (d₁ + d₂) hcomp
  rw [decode_product P F.property.supported G.property.supported] at hd
  simpa only [F, G, arcToFoam_val, decode_encode] using hd

omit [DecidableEq E] in
/-- `arcDegree` vanishes strictly below the undotted degree `|E| - c(a, b)`. -/
theorem arcDegree_eq_bot_of_lt (a b : Arc P k E) {d : ℤ}
    (hd : d < undottedDegree (b.perm⁻¹ * a.perm)) :
    arcDegree P a b d = ⊥ := by
  classical
  rw [undottedDegree_eq_card_sub_circles P a b] at hd
  rw [arcDegree, iSup_eq_bot]
  intro n
  have hne : d ≠ (Fintype.card E : ℤ) -
      Fintype.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) + 2 * n := by
    simp only [Arc₀.circles] at hd
    omega
  rw [ite_eq_right hne]

omit [DecidableEq E] in
/-- `arcDegree` vanishes when `d - undottedDegree (b⁻¹ a)` is odd. -/
theorem arcDegree_eq_bot_of_parity (a b : Arc P k E) {d : ℤ}
    (hodd : ¬ ∃ n : ℕ, d = undottedDegree (b.perm⁻¹ * a.perm) + 2 * n) :
    arcDegree P a b d = ⊥ := by
  classical
  rw [arcDegree, iSup_eq_bot]
  intro n
  have hne : d ≠ (Fintype.card E : ℤ) -
      Fintype.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) + 2 * n := by
    intro h
    apply hodd
    refine ⟨n, ?_⟩
    rw [undottedDegree_eq_card_sub_circles P a b]
    simpa only [Arc₀.circles] using h
  rw [ite_eq_right hne]

/-- The actual generated homogeneous matching foam module vanishes strictly below the undotted
degree `|E| - c(a, b)`. -/
theorem foamSub_eq_bot_of_lt (a b : Arc P k E) {d : ℤ}
    (hd : d < undottedDegree (b.perm⁻¹ * a.perm)) :
    foamSub P k (web a.perm) (web b.perm) d = ⊥ := by
  rw [eq_bot_iff]
  intro M hM
  rw [Submodule.mem_bot]
  have hmem : decode (k := k) P M ∈ arcDegree P a b d := decode_mem_arcDegree P a b d hM
  rw [arcDegree_eq_bot_of_lt P a b hd, Submodule.mem_bot] at hmem
  simpa only [hmem, map_zero] using (encode_decode (k := k) P hM.supported).symm

/-- The actual generated matching foam module vanishes whenever `d` does not have the parity
`undottedDegree (b⁻¹ a) + 2n`. -/
theorem foamSub_eq_bot_of_parity (a b : Arc P k E) {d : ℤ}
    (hodd : ¬ ∃ n : ℕ, d = undottedDegree (b.perm⁻¹ * a.perm) + 2 * n) :
    foamSub P k (web a.perm) (web b.perm) d = ⊥ := by
  rw [eq_bot_iff]
  intro M hM
  rw [Submodule.mem_bot]
  have hmem : decode (k := k) P M ∈ arcDegree P a b d := decode_mem_arcDegree P a b d hM
  rw [arcDegree_eq_bot_of_parity P a b hodd, Submodule.mem_bot] at hmem
  simpa only [hmem, map_zero] using (encode_decode (k := k) P hM.supported).symm

/-! ### 1.2 Coherence of `foamEquivDecoded`, `arcFoamEquiv`, `decodeHom`, and `reducedDecode` -/

/-- Composing `arcFoamEquiv` with `foamEquivDecoded` is the canonical equality equivalence from
`normalForm`. -/
theorem foamEquivDecoded_comp_arcFoamEquiv (a b : Arc P k E) (d : ℤ) (f : arcDegree P a b d) :
    (foamEquivDecoded P a b d (arcFoamEquiv P a b d f)).val = f.val := by
  change decode (k := k) P (encode (k := k) P f.val) = f.val
  exact decode_encode P f.val

/-- Matrix composition of encoded arc elements agrees with `arcFoamEquiv` of the weighted arc
product. -/
theorem arcFoamEquiv_comp_val {a b c : Arc P k E} {d₁ d₂ : ℤ}
    (f : arcDegree P a b d₁) (g : arcDegree P b c d₂) :
    (arcFoamEquiv P a b d₁ f).val ⬝ (arcFoamEquiv P b c d₂ g).val =
      (arcFoamEquiv P a c (d₁ + d₂)
        ⟨f.val * g.val * P.theta, arcDegree_mul_theta_mem P f.property g.property⟩).val := by
  simp only [arcFoamEquiv_val, encode_product]

/-- `arcFoamEquiv` sends the degree-zero identity element to the web projector `(web a).proj`. -/
theorem arcFoamEquiv_id_val (a : Arc P k E) :
    (arcFoamEquiv P a a 0 ⟨P.lam 1, lam_one_mem_arcDegree P a⟩).val = (web a.perm).proj :=
  encode_identity P a.perm

/-- `decodeHom` is injective on every homogeneous matching foam Hom module. -/
theorem decodeHom_injective (a b : Arc P k E) (n m : ℤ) :
    Function.Injective (decodeHom P a b n m) := by
  intro f g h
  apply Subtype.ext
  have hval : decode (k := k) P f.val = decode (k := k) P g.val := by
    rw [← decodeHom_val P a b n m f, ← decodeHom_val P a b n m g, h]
  exact (encode_decode P f.property.supported).symm.trans
    ((congrArg (encode (k := k) P) hval).trans (encode_decode P g.property.supported))

/-- The image of `decodeHom` is precisely the homogeneous arc submodule `arcHomDegree`. -/
theorem decodeHom_range (a b : Arc P k E) (n m : ℤ) :
    LinearMap.range (decodeHom P a b n m) = arcHomDegree P a b (m - n) := by
  rw [decodeHom, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, arcInclusion_range]

/-- Explicit linear equivalence between homogeneous matching foams and `arcHomDegree`. -/
def foamEquivArcHomDegree (a b : Arc P k E) (n m : ℤ) :
    (obj P a n ⟶ obj P b m) ≃ₗ[k] arcHomDegree P a b (m - n) :=
  (LinearEquiv.ofInjective (decodeHom P a b n m) (decodeHom_injective P a b n m)).trans
    (LinearEquiv.ofEq _ _ (decodeHom_range P a b n m))

@[simp] theorem foamEquivArcHomDegree_val (a b : Arc P k E) (n m : ℤ)
    (f : obj P a n ⟶ obj P b m) :
    (foamEquivArcHomDegree P a b n m f).val = decodeHom P a b n m f := rfl

/-- The two routes from `arcDegree ⧸ arcTeeRelation` to `Arc₀.homDeg` (direct vs via
`FoamCat₀`) coincide identically. -/
theorem reducedHomEquiv_comp_reducedMatchingHomEquiv (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (n m : ℤ)
    (x : arcDegree P a b (m - n) ⧸ arcTeeRelation P a b (m - n)) :
    reducedHomEquiv P hT a b n m (reducedMatchingHomEquiv P a b n m x) =
      reducedArcDegreeEquiv P hT a b (m - n) x := by
  simp [reducedHomEquiv]

/-- `reducedDecode` is injective on every reduced homogeneous matching Hom module. -/
theorem reducedDecode_injective (hT : Transcendental k P.teeVal) (a b : Arc P k E) (n m : ℤ) :
    Function.Injective (reducedDecode P hT a b n m) :=
  Subtype.val_injective.comp (reducedHomEquiv P hT a b n m).injective

/-- Every output of `reducedDecode` lies in `Arc₀.homDeg hT a b (m - n)`. -/
theorem reducedDecode_mem_homDeg (hT : Transcendental k P.teeVal) (a b : Arc P k E) (n m : ℤ)
    (f : (FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) :
    reducedDecode P hT a b n m f ∈ Arc₀.homDeg hT a b (m - n) :=
  (reducedHomEquiv P hT a b n m f).property

/-- The range of `reducedDecode` is precisely `Arc₀.homDeg hT a b (m - n)`. -/
theorem reducedDecode_range (hT : Transcendental k P.teeVal) (a b : Arc P k E) (n m : ℤ) :
    LinearMap.range (reducedDecode P hT a b n m) = Arc₀.homDeg hT a b (m - n) := by
  rw [reducedDecode, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype]

/-- A reduced matching foam morphism vanishes iff its decoded `Arc₀` morphism vanishes. -/
theorem reducedDecode_eq_zero_iff (hT : Transcendental k P.teeVal) (a b : Arc P k E) (n m : ℤ)
    (f : (FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) :
    reducedDecode P hT a b n m f = 0 ↔ f = 0 :=
  ⟨fun h => reducedDecode_injective P hT a b n m (h.trans (map_zero _).symm),
    fun h => h ▸ map_zero _⟩

/-- The `T`-multiplication action on homogeneous matching foams corresponds under `decodeHom` to
`Arc₀.teeMul`. -/
theorem decodeHom_tee_mul (a b : Arc P k E) (n m : ℤ) (f : obj P a n ⟶ obj P b m) :
    decodeHom P a b n (m + 4)
        ⟨P.teeVal • f.val, (f.property.tee_mul P).of_eq (show (m - n) + 4 = (m + 4) - n by
          omega)⟩ =
      Arc₀.teeMul a b (decodeHom P a b n m f) := by
  apply Subtype.ext
  rw [decodeHom_val, Arc₀.teeMul_val, decodeHom_val]
  exact decode_tee P f.val

/-! ### 1.3 Graded ranks and finiteness of reduced matching foam Hom modules -/

/-- Every reduced homogeneous matching foam Hom module is finitely generated over `k`. -/
theorem reducedMatchingHom_finite (hT : Transcendental k P.teeVal) (a b : Arc P k E) (n m : ℤ) :
    Module.Finite k
      ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) :=
  Module.Finite.equiv (reducedHomEquiv P hT a b n m).symm

/-- The `k`-rank of a reduced matching foam Hom module equals the rank of `Arc₀.homDeg`. -/
theorem reducedMatchingHom_finrank_eq_arc (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (n m : ℤ) :
    Module.finrank k
        ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) =
      Module.finrank k (Arc₀.homDeg hT a b (m - n)) :=
  LinearEquiv.finrank_eq (reducedHomEquiv P hT a b n m)

open Classical in
/-- **Explicit binomial rank formula** for reduced homogeneous matching foam Hom modules
(Paper F Lemma 2.2, l.1206–1211). -/
theorem reducedMatchingHom_finrank [Nontrivial k] (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (n m : ℤ) :
    Module.finrank k
        ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) =
      ∑ j ∈ (Finset.range (Arc₀.circles a b + 1)).filter
        (fun j : ℕ => m - n = (Fintype.card E : ℤ) - Arc₀.circles a b + 2 * j),
        (Arc₀.circles a b).choose j := by
  rw [reducedMatchingHom_finrank_eq_arc P hT a b n m, Arc₀.finrank_homDeg]

/-- The reduced matching foam Hom module has rank `1` on the diagonal in degree `0`. -/
theorem reducedMatchingHom_finrank_self_zero [Nontrivial k] (hT : Transcendental k P.teeVal)
    (a : Arc P k E) (n : ℤ) :
    Module.finrank k
        ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P a n)) =
      1 := by
  classical
  rw [reducedMatchingHom_finrank P hT a a n n, sub_self, Arc₀.circles_self, sub_self]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    have hmem := (Finset.mem_filter.mp hj).2
    omega
  · intro h0
    exfalso
    apply h0
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩

/-- **Noncrossing matching rank formula**: on the noncrossing matching family, reduced matching
foam Hom modules have exact rank `arcRank m (a.circleCount b) (m' - n')`. -/
theorem reducedMatchingHom_noncrossing_finrank [Nontrivial k] (hT : Transcendental k P.teeVal)
    {m : ℕ} (r a b : Matching m) (n₁ n₂ : ℤ) :
    Module.finrank k
        ((FoamCat₀.reduce P k (Matching.Evens m)).obj (obj P (Matching.toArc P k r a) n₁) ⟶
          (FoamCat₀.reduce P k (Matching.Evens m)).obj (obj P (Matching.toArc P k r b) n₂)) =
      arcRank m (a.circleCount b) (n₂ - n₁) := by
  rw [reducedMatchingHom_finrank_eq_arc P hT, Matching.finrank_homDeg_toArc]

/-- The `k`-rank of the quotient `foamSub ⧸ foamTeeRelation` matches `Arc₀.homDeg`. -/
theorem foamSubQuot_finrank_eq_arc (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (d : ℤ) :
    Module.finrank k (foamSub P k (web a.perm) (web b.perm) d ⧸ foamTeeRelation P a b d) =
      Module.finrank k (Arc₀.homDeg hT a b d) :=
  LinearEquiv.finrank_eq ((reducedArcFoamEquiv P a b d).symm.trans
    (reducedArcDegreeEquiv P hT a b d))

/-! ### 1.4 Bundled Package 1: Matching Lattice, Generators, Spanning & Fibre Decoder -/

/-- Bundled package uniting `MatchingLattice`, `MatchingGenerators`, `MatchingSpanning`,
`MatchingFibre`, and `MatchingDecoder` for a fixed pigment ring and transcendence witness
(Paper F Lemma 2.2, l.1196–1232). -/
structure MatchingLatticeFibreDecoderPackage
    (E : Type) [Fintype E] [DecidableEq E]
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (hT : Transcendental k P.teeVal) where
  /-- Lattice normal form holds for all permutations and all quantum degrees. -/
  normal_form : NormalForm (O := E) (k := k) P
  /-- Homogeneous matching foams are linearly equivalent to `arcDegree` in every degree. -/
  foamEquiv : ∀ (a b : Arc P k E) (d : ℤ),
    arcDegree P a b d ≃ₗ[k] foamSub P k (web a.perm) (web b.perm) d
  /-- Homogeneous matching foams vanish below the undotted degree. -/
  vanishing_below : ∀ (a b : Arc P k E) {d : ℤ},
    d < undottedDegree (b.perm⁻¹ * a.perm) → foamSub P k (web a.perm) (web b.perm) d = ⊥
  /-- Weighted arc composition preserves `arcDegree` and adds degrees. -/
  degree_mul_closed : ∀ {a b c : Arc P k E} {d₁ d₂ : ℤ} {f g : ColFun E R},
    f ∈ arcDegree P a b d₁ → g ∈ arcDegree P b c d₂ →
      f * g * P.theta ∈ arcDegree P a c (d₁ + d₂)
  /-- `decodeHom` identifies homogeneous matching foams with `arcHomDegree`, preserving ids
  and composition. -/
  decodeEquiv : ∀ (a b : Arc P k E) (n m : ℤ),
    (obj P a n ⟶ obj P b m) ≃ₗ[k] arcHomDegree P a b (m - n)
  /-- `decodeHom` preserves identities and composition. -/
  decode_functorial :
    (∀ (a : Arc P k E) (n : ℤ), decodeHom P a a n n (𝟙 (obj P a n)) = 𝟙 a) ∧
    (∀ (a b c : Arc P k E) (n m l : ℤ) (f : obj P a n ⟶ obj P b m) (g : obj P b m ⟶ obj P c l),
      decodeHom P a c n l (f ≫ g) = decodeHom P a b n m f ≫ decodeHom P b c m l g)
  /-- Reduced matching foam Homs identify with `Arc₀.homDeg` at arbitrary shifts. -/
  reducedEquiv : ∀ (a b : Arc P k E) (n m : ℤ),
    ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) ≃ₗ[k]
      Arc₀.homDeg hT a b (m - n)
  /-- `reducedDecode` is injective, preserves identities and composition, and has range
  `Arc₀.homDeg`. -/
  reduced_decode_laws :
    (∀ (a b : Arc P k E) (n m : ℤ), Function.Injective (reducedDecode P hT a b n m)) ∧
    (∀ (a b : Arc P k E) (n m : ℤ),
      LinearMap.range (reducedDecode P hT a b n m) = Arc₀.homDeg hT a b (m - n)) ∧
    (∀ (a : Arc P k E) (n : ℤ),
      reducedDecode P hT a a n n (𝟙 ((FoamCat₀.reduce P k E).obj (obj P a n))) =
        𝟙 ((Arc₀.reduce P k E).obj a)) ∧
    (∀ (a b c : Arc P k E) (n m l : ℤ)
      (f : (FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m))
      (g : (FoamCat₀.reduce P k E).obj (obj P b m) ⟶ (FoamCat₀.reduce P k E).obj (obj P c l)),
      reducedDecode P hT a c n l (f ≫ g) =
        reducedDecode P hT a b n m f ≫ reducedDecode P hT b c m l g)
  /-- Graded ranks of reduced matching foam Homs equal `Arc₀.homDeg` ranks. -/
  graded_finrank : ∀ (a b : Arc P k E) (n m : ℤ),
    Module.finrank k
        ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) =
      Module.finrank k (Arc₀.homDeg hT a b (m - n))

/-- Constructive builder for `MatchingLatticeFibreDecoderPackage`. -/
def MatchingLatticeFibreDecoderPackage.build (hT : Transcendental k P.teeVal) :
    MatchingLatticeFibreDecoderPackage E R k P hT where
  normal_form := normalForm P
  foamEquiv := fun a b d => arcFoamEquiv P a b d
  vanishing_below := fun a b _ hd => foamSub_eq_bot_of_lt P a b hd
  degree_mul_closed := fun hf hg => arcDegree_mul_theta_mem P hf hg
  decodeEquiv := fun a b n m => foamEquivArcHomDegree P a b n m
  decode_functorial := ⟨fun a n => decodeHom_id P a n, fun a b c n m l f g =>
    decodeHom_comp P a b c n m l f g⟩
  reducedEquiv := fun a b n m => reducedHomEquiv P hT a b n m
  reduced_decode_laws :=
    ⟨fun a b n m => reducedDecode_injective P hT a b n m,
     fun a b n m => reducedDecode_range P hT a b n m,
     fun a n => reducedDecode_id P hT a n,
     fun a b c n m l f g => reducedDecode_comp P hT a b c n m l f g⟩
  graded_finrank := fun a b n m => reducedMatchingHom_finrank_eq_arc P hT a b n m

end LatticeGeneratorsSpanningFibreDecoder

/-! ## Section 2: Single-Crossing Matching DG & Transfer Package -/

section SingleCrossingDGTransfer

variable {E : Type} [Fintype E] [DecidableEq E]
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

/-! ### 2.1 Single-matching complexes, bigraded homology, and strict chain inverses -/

/-- Each quantum-`q` summand of the single-matching reduced Hom complex has exact `k`-rank equal
to `Module.finrank k (Arc₀.homDeg hT a b q)`. -/
theorem singleHomQ_finrank (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    Module.finrank k (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).V =
      Module.finrank k (Arc₀.homDeg hT a b q) :=
  LinearEquiv.finrank_eq (singleArcEquiv P hT a b q)

/-- For noncrossing matchings, the quantum-`q` summand of the single-matching reduced Hom
complex has exact rank `arcRank m (a.circleCount b) q`. -/
theorem singleHomQ_finrank_noncrossing [Nontrivial k] (hT : Transcendental k P.teeVal)
    {m : ℕ} (r a b : Matching m) (q : ℤ) :
    Module.finrank k
        (FoamCat.Reduced.homComplexQ (matchingCx P (Matching.toArc P k r a))
          (matchingCx P (Matching.toArc P k r b)) q).V =
      arcRank m (a.circleCount b) q := by
  rw [singleHomQ_finrank P hT, Matching.finrank_homDeg_toArc]

/-- The single-matching Hom comparison `homMap` is bijective on underlying chains. -/
theorem homMap_bijective (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    Function.Bijective (homMap P hT a b).f :=
  (homEquiv P hT a b).bijective

/-- The inverse comparison `homInv` is bijective on underlying chains. -/
theorem homInv_bijective (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    Function.Bijective (homInv P hT a b).f :=
  (homEquiv P hT a b).symm.bijective

/-- The inverse comparison `homInv` is a quasi-isomorphism on bigraded homology. -/
theorem homInv_quasiIso (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (homInv P hT a b).QuasiIso :=
  (homInv P hT a b).quasiIso_of_bijective (homInv_bijective P hT a b)

/-- Total cohomology equivalence between the reduced single-matching foam Hom complex and the
`Arc₀` Hom complex. -/
def homMapHEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).H ≃ₗ[k]
      (Arc₀.homComplex hT a b).H :=
  LinearEquiv.ofBijective (homMap P hT a b).mapH (homMap_quasiIso P hT a b)

@[simp] theorem homMapHEquiv_apply (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    (ξ : (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).H) :
    homMapHEquiv P hT a b ξ = (homMap P hT a b).mapH ξ := rfl

/-- `homMap` identifies every homogeneous cohomology piece `Hdeg h q` of the reduced
single-matching Hom complex with that of `Arc₀.homComplex`. -/
theorem homMap_mapH_Hdeg (hT : Transcendental k P.teeVal) (a b : Arc P k E) (h q : ℤ) :
    ((FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).Hdeg h q).map
        (homMap P hT a b).mapH =
      (Arc₀.homComplex hT a b).Hdeg h q :=
  (homMap P hT a b).mapH_Hdeg_of_bijective (homMap_bijective P hT a b) h q

/-- Explicit `k`-linear equivalence on every `(h, q)` cohomology piece induced by `homMap`. -/
def homMapHdegEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) (h q : ℤ) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).Hdeg h q ≃ₗ[k]
      (Arc₀.homComplex hT a b).Hdeg h q :=
  (LinearEquiv.submoduleMap (homMapHEquiv P hT a b) _).trans
    (LinearEquiv.ofEq _ _ (homMap_mapH_Hdeg P hT a b h q))

/-- Since `Arc₀.homComplex` has zero differential, its `(0, q)` cohomology identifies canonically
with `Arc₀.homDeg hT a b q`. -/
def arcHomComplexHdegZeroEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    (Arc₀.homComplex hT a b).Hdeg 0 q ≃ₗ[k] Arc₀.homDeg hT a b q :=
  ((Arc₀.homComplex hT a b).degEquivHdeg rfl 0 q).symm.trans
    (LinearEquiv.ofEq _ _ (by simp [Arc₀.homComplex]))

/-- The `(0, q)` cohomology of the reduced single-matching foam Hom complex identifies
canonically with `Arc₀.homDeg hT a b q`. -/
def matchingHomHdegZeroEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).Hdeg 0 q ≃ₗ[k]
      Arc₀.homDeg hT a b q :=
  (homMapHdegEquiv P hT a b 0 q).trans (arcHomComplexHdegZeroEquiv P hT a b q)

omit [DecidableEq E] in
/-- The cohomology of `Arc₀.homComplex` vanishes off homological degree `0`. -/
theorem arcHomComplex_Hdeg_ne_zero (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    {h : ℤ} (hh : h ≠ 0) (q : ℤ) :
    (Arc₀.homComplex hT a b).Hdeg h q = ⊥ := by
  rw [(Arc₀.homComplex hT a b).Hdeg_eq_map_clsMap rfl h q]
  have hdeg : (Arc₀.homComplex hT a b).deg h q = ⊥ := by
    change (if h = 0 then Arc₀.homDeg hT a b q else ⊥) = ⊥
    exact ite_eq_right hh
  rw [hdeg, Submodule.map_bot]

/-- The cohomology of the reduced single-matching Hom complex vanishes off homological degree
`0`. -/
theorem matchingHom_Hdeg_ne_zero (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    {h : ℤ} (hh : h ≠ 0) (q : ℤ) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).Hdeg h q = ⊥ := by
  have heq := homMap_mapH_Hdeg P hT a b h q
  rw [arcHomComplex_Hdeg_ne_zero P hT a b hh q] at heq
  rw [eq_bot_iff]
  intro ξ hξ
  have h0 : (homMap P hT a b).mapH ξ = 0 := by
    have hm : (homMap P hT a b).mapH ξ ∈
        ((FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).Hdeg h q).map
          (homMap P hT a b).mapH := ⟨ξ, hξ, rfl⟩
    rw [heq, Submodule.mem_bot] at hm
    exact hm
  exact (Submodule.mem_bot k).2 ((homMap_quasiIso P hT a b).1 (h0.trans (map_zero _).symm))

/-- Exact `k`-rank of the `(0, q)` cohomology of the reduced single-matching Hom complex. -/
theorem matchingHom_Hdeg_zero_finrank (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    Module.finrank k
        ((FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).Hdeg 0 q) =
      Module.finrank k (Arc₀.homDeg hT a b q) :=
  LinearEquiv.finrank_eq (matchingHomHdegZeroEquiv P hT a b q)

omit [DecidableEq E] in
/-- Exact `k`-rank of `(Arc₀.homComplex hT a b).Hdeg 0 q`. -/
theorem arcHomComplex_Hdeg_zero_finrank (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (q : ℤ) :
    Module.finrank k ((Arc₀.homComplex hT a b).Hdeg 0 q) =
      Module.finrank k (Arc₀.homDeg hT a b q) := by
  classical
  exact LinearEquiv.finrank_eq (arcHomComplexHdegZeroEquiv P hT a b q)

/-- Total cohomology of `FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)` identifies
with the total `Arc₀` Hom module. -/
def matchingHomTotalHEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).H ≃ₗ[k]
      ((Arc₀.reduce P k E).obj a ⟶ (Arc₀.reduce P k E).obj b) :=
  let C := FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)
  (LinearEquiv.ofBijective _ (C.clsMap_bijective (hom_d_zero P a b))).symm.trans
    (homEquiv P hT a b)

/-- Sending an element of `Arc₀.homDeg hT a b q` back via `(homEquiv P hT a b).symm` lands in the
`q`-th quantum summand `homIncl`. -/
theorem homEquiv_symm_mem_homIncl (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ)
    (x : Arc₀.homDeg hT a b q) :
    (homEquiv P hT a b).symm x.val =
      FoamCat.Reduced.homIncl (matchingCx P a) (matchingCx P b) q
        ((singleArcEquiv P hT a b q).symm x) := by
  apply (homEquiv P hT a b).injective
  rw [LinearEquiv.apply_symm_apply, homEquiv_incl]
  have hs := congrArg Subtype.val ((singleArcEquiv P hT a b q).apply_symm_apply x)
  exact hs.symm

/-! ### 2.2 Strict dg-equivalences, linearity of `matchingDG`, and explicit inverse functors -/

/-- The inverse dg functor `fromArcDG` is quasi-fully-faithful. -/
theorem fromArcDG_quasiFullyFaithful (hT : Transcendental k P.teeVal) :
    (fromArcDG (E := E) P hT).IsQuasiFullyFaithful :=
  fun a b => homInv_quasiIso P hT a b

/-- The inverse dg functor `fromArcDG` is bijective on objects. -/
theorem fromArcDG_obj_bijective (hT : Transcendental k P.teeVal) :
    Function.Bijective (fromArcDG (E := E) P hT).obj :=
  Function.bijective_id

/-- The family inverse dg functor `fromArcDGOn` is quasi-fully-faithful on every matching
family. -/
theorem fromArcDGOn_quasiFullyFaithful (hT : Transcendental k P.teeVal) {I : Type}
    (A : I → Arc P k E) :
    (fromArcDGOn P hT A).IsQuasiFullyFaithful :=
  fun i j => homInv_quasiIso P hT (A i) (A j)

/-- `homInv` and `homMap` compose strictly to the identity chain map on `matchingDG`. -/
theorem homInv_comp_homMap (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (homInv P hT a b).comp (homMap P hT a b) =
      GComplex.Hom.id (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)) := by
  cases h1 : (homInv P hT a b).comp (homMap P hT a b)
  cases h2 : GComplex.Hom.id (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b))
  congr 1
  ext x
  have hx := congrArg (fun φ => φ.f x) h1
  have hy := congrArg (fun φ => φ.f x) h2
  rw [← hx, ← hy]
  exact homInv_homMap P hT a b x

/-- `homMap` and `homInv` compose strictly to the identity chain map on `Arc₀.dgCat`. -/
theorem homMap_comp_homInv (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (homMap P hT a b).comp (homInv P hT a b) =
      GComplex.Hom.id (Arc₀.homComplex hT a b) := by
  cases h1 : (homMap P hT a b).comp (homInv P hT a b)
  cases h2 : GComplex.Hom.id (Arc₀.homComplex hT a b)
  congr 1
  ext x
  have hx := congrArg (fun φ => φ.f x) h1
  have hy := congrArg (fun φ => φ.f x) h2
  rw [← hx, ← hy]
  exact homMap_homInv P hT a b x

/-- **Linearity of `matchingDG`**: every morphism complex in `matchingDG P` has zero differential
and is concentrated in homological degree `0`, bridging `MatchingSingle`, `MatchingDG`, and
`MatchingTransfer`. -/
theorem matchingDG_isLinear : (matchingDG (k := k) (E := E) P).IsLinear where
  d_eq_zero a b x := by
    change (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).d x = 0
    rw [hom_d_zero P a b]
    rfl
  mem_hPart a b x := by
    change x ∈ (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).hPart 0
    refine (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).mem_of_deg_le _
      (fun h q y hy => ?_) x
    by_cases hh : h = 0
    · subst h
      exact Submodule.mem_iSup_of_mem q hy
    · have hbot : (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).deg h q = ⊥ := by
        refine eq_bot_iff.mpr (GComplex.sum_deg_le fun r z hz => ?_)
        rw [single_degree P a b r h q] at hz
        split_ifs at hz with hqr
        · rw [Submodule.mem_bot] at hz
          simp [hz]
        · rw [Submodule.mem_bot] at hz
          simp [hz]
      rw [hbot, Submodule.mem_bot] at hy
      rw [hy]
      exact zero_mem _

/-- Every restricted matching-family dg category `matchingDGOn P A` is linear. -/
theorem matchingDGOn_isLinear {I : Type} (A : I → Arc P k E) :
    (matchingDGOn P A).IsLinear where
  d_eq_zero i j x := (matchingDG_isLinear P).d_eq_zero (A i) (A j) x
  mem_hPart i j x := (matchingDG_isLinear P).mem_hPart (A i) (A j) x

/-- In particular, the noncrossing matching dg category is linear. -/
theorem noncrossingDG_isLinear {m : ℕ} (r : Matching m) :
    (matchingDGOn P (Matching.toArc P k r)).IsLinear :=
  matchingDGOn_isLinear P (Matching.toArc P k r)

/-- Explicit inverse functor `Arc₀ P k E ⥤ TotalMatching P` to `toArcFunctor`. -/
def fromArcFunctor (hT : Transcendental k P.teeVal) :
    Arc₀ P k E ⥤ TotalMatching (k := k) (E := E) P where
  obj X := ⟨X.as⟩
  map {X Y} f := (homEquiv P hT X.as Y.as).symm f
  map_id X := by
    apply (homEquiv P hT X.as X.as).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (homEquiv_id P hT X.as).symm
  map_comp {X Y Z} f g := by
    apply (homEquiv P hT X.as Z.as).injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = homEquiv P hT X.as Z.as
      (FoamCat.Reduced.homCompL (matchingCx P X.as) (matchingCx P Y.as) (matchingCx P Z.as)
        ((homEquiv P hT Y.as Z.as).symm g) ((homEquiv P hT X.as Y.as).symm f))
    rw [homEquiv_comp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

instance fromArcFunctor_additive (hT : Transcendental k P.teeVal) :
    (fromArcFunctor (E := E) P hT).Additive where
  map_add {X Y} f g := (homEquiv P hT X.as Y.as).symm.map_add f g

instance fromArcFunctor_linear (hT : Transcendental k P.teeVal) :
    (fromArcFunctor (E := E) P hT).Linear k where
  map_smul {X Y} f r := (homEquiv P hT X.as Y.as).symm.map_smul r f

/-- `toArcFunctor` and `fromArcFunctor` cancel strictly on all `TotalMatching` morphisms. -/
@[simp] theorem fromArcFunctor_toArcFunctor_map (hT : Transcendental k P.teeVal)
    {X Y : TotalMatching (k := k) (E := E) P} (f : X ⟶ Y) :
    (fromArcFunctor P hT).map ((toArcFunctor P hT).map f) = f :=
  (homEquiv P hT X.arc Y.arc).symm_apply_apply f

/-- `fromArcFunctor` and `toArcFunctor` cancel strictly on all `Arc₀` morphisms. -/
@[simp] theorem toArcFunctor_fromArcFunctor_map (hT : Transcendental k P.teeVal)
    {X Y : Arc₀ P k E} (f : X ⟶ Y) :
    (toArcFunctor P hT).map ((fromArcFunctor P hT).map f) = f :=
  (homEquiv P hT X.as Y.as).apply_symm_apply f

/-- Explicit inverse functor on any matching family `A : I → Arc P k E`. -/
def fromArcOn (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    arcOn P A ⥤ totalMatchingOn P A where
  obj i := i
  map {i j} f := InducedCategory.homMk ((homEquiv P hT (A i) (A j)).symm f.hom)
  map_id i := InducedCategory.hom_ext (by
    apply (homEquiv P hT (A i) (A i)).injective
    change homEquiv P hT (A i) (A i) ((homEquiv P hT (A i) (A i)).symm (𝟙 _)) =
      homEquiv P hT (A i) (A i) (FoamCat.Reduced.homId (matchingCx P (A i)))
    rw [LinearEquiv.apply_symm_apply]
    exact (homEquiv_id P hT (A i)).symm)
  map_comp {i j l} f g := InducedCategory.hom_ext (by
    apply (homEquiv P hT (A i) (A l)).injective
    change homEquiv P hT (A i) (A l) ((homEquiv P hT (A i) (A l)).symm (f.hom ≫ g.hom)) =
      homEquiv P hT (A i) (A l)
        (FoamCat.Reduced.homCompL (matchingCx P (A i)) (matchingCx P (A j)) (matchingCx P (A l))
          ((homEquiv P hT (A j) (A l)).symm g.hom) ((homEquiv P hT (A i) (A j)).symm f.hom))
    rw [LinearEquiv.apply_symm_apply, homEquiv_comp, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply])

@[simp] theorem fromArcOn_toArcOn_map (hT : Transcendental k P.teeVal) {I : Type}
    (A : I → Arc P k E) {i j : totalMatchingOn P A} (f : i ⟶ j) :
    (fromArcOn P hT A).map ((toArcOn P hT A).map f) = f :=
  InducedCategory.hom_ext ((homEquiv P hT (A i) (A j)).symm_apply_apply f.hom)

@[simp] theorem toArcOn_fromArcOn_map (hT : Transcendental k P.teeVal) {I : Type}
    (A : I → Arc P k E) {i j : arcOn P A} (f : i ⟶ j) :
    (toArcOn P hT A).map ((fromArcOn P hT A).map f) = f :=
  InducedCategory.hom_ext ((homEquiv P hT (A i) (A j)).apply_symm_apply f.hom)

/-! ### 2.3 Bigraded deformation retracts, homology transfer, and derived-end lifting -/

/-- Any bigraded deformation retract induces an explicit `k`-linear equivalence on total
cohomology. -/
def deformationRetractHEquiv {A B : GComplex k} (r : GComplex.DeformationRetract A B) :
    A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective r.project.mapH r.project_quasiIso

@[simp] theorem deformationRetractHEquiv_apply {A B : GComplex k}
    (r : GComplex.DeformationRetract A B) (ξ : A.H) :
    deformationRetractHEquiv r ξ = r.project.mapH ξ := rfl

/-- The inverse of `deformationRetractHEquiv` is `r.embed.mapH`. -/
theorem deformationRetractHEquiv_symm_apply {A B : GComplex k}
    (r : GComplex.DeformationRetract A B) (η : B.H) :
    (deformationRetractHEquiv r).symm η = r.embed.mapH η := by
  apply (deformationRetractHEquiv r).injective
  rw [LinearEquiv.apply_symm_apply, deformationRetractHEquiv_apply, ← GComplex.Hom.mapH_comp]
  exact ((GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id B) r.project_include η).trans
    (GComplex.Hom.mapH_id B η)).symm

/-- A bigraded deformation retract identifies every `(h, q)` cohomology piece `A.Hdeg h q` with
`B.Hdeg h q`. -/
theorem deformationRetract_mapH_Hdeg {A B : GComplex k}
    (r : GComplex.DeformationRetract A B) (h q : ℤ) :
    (A.Hdeg h q).map r.project.mapH = B.Hdeg h q := by
  apply le_antisymm
  · exact Submodule.map_le_iff_le_comap.mpr fun _ hx => r.project.mapH_mem_Hdeg hx
  · intro η hη
    refine ⟨r.embed.mapH η, r.embed.mapH_mem_Hdeg hη, ?_⟩
    rw [← GComplex.Hom.mapH_comp]
    exact (GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id B) r.project_include η).trans
      (GComplex.Hom.mapH_id B η)

/-- Explicit `k`-linear equivalence on each `(h, q)` cohomology piece induced by a deformation
retract. -/
def deformationRetractHdegEquiv {A B : GComplex k}
    (r : GComplex.DeformationRetract A B) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  (LinearEquiv.submoduleMap (deformationRetractHEquiv r) (A.Hdeg h q)).trans
    (LinearEquiv.ofEq _ _ (deformationRetract_mapH_Hdeg r h q))

/-- Whenever two foam complexes `K, L` reduce to matching generators `matchingCx P a` and
`matchingCx P b`, their reduced Hom cohomology identifies canonically with
`(Arc₀.homComplex hT a b).H`. -/
def matchingRetractHEquiv (hT : Transcendental k P.teeVal)
    {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) :
    (FoamCat.Reduced.homComplex K L).H ≃ₗ[k] (Arc₀.homComplex hT a b).H :=
  deformationRetractHEquiv (MatchingModel.homDeformationRetract hT e f)

/-- On every `(0, q)` bidegree, the reduced Hom cohomology of `K, L` identifies canonically with
`Arc₀.homDeg hT a b q`. -/
def matchingRetractHdegZeroEquiv (hT : Transcendental k P.teeVal)
    {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) (q : ℤ) :
    (FoamCat.Reduced.homComplex K L).Hdeg 0 q ≃ₗ[k] Arc₀.homDeg hT a b q :=
  (deformationRetractHdegEquiv (MatchingModel.homDeformationRetract hT e f) 0 q).trans
    (arcHomComplexHdegZeroEquiv P hT a b q)

/-- Off homological degree `0`, the reduced Hom cohomology of any complexes reducing to matching
generators vanishes. -/
theorem matchingRetract_Hdeg_ne_zero (hT : Transcendental k P.teeVal)
    {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b))
    {h : ℤ} (hh : h ≠ 0) (q : ℤ) :
    (FoamCat.Reduced.homComplex K L).Hdeg h q = ⊥ :=
  (MatchingModel.homDeformationRetract hT e f).cohomology_eq_bot
    (fun h' _ hh' => by
      change (if h' = 0 then Arc₀.homDeg hT a b _ else ⊥) = ⊥
      exact ite_eq_right hh') hh

/-- Exact `k`-rank of the `(0, q)` reduced Hom cohomology of complexes reducing to matching
generators. -/
theorem matchingRetract_Hdeg_zero_finrank (hT : Transcendental k P.teeVal)
    {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) (q : ℤ) :
    Module.finrank k ((FoamCat.Reduced.homComplex K L).Hdeg 0 q) =
      Module.finrank k (Arc₀.homDeg hT a b q) :=
  LinearEquiv.finrank_eq (matchingRetractHdegZeroEquiv P hT e f q)

omit [Fintype E] [DecidableEq E] in
/-- Equivariant degree-zero models furnish negative-degree exactness `Strict.NoNegHomQ` for
`FoamCat.dgCatOn`. -/
theorem foamQTransfer_noNegHom {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGCat.DGFunctor C (FoamCat.dgCatOn F)}
    {M N : C.Obj → Cx (FoamCat P k E)}
    (e : ∀ a, Cx.HEquiv (F (U.obj a)) (M a)) (f : ∀ b, Cx.HEquiv (F (V.obj b)) (N b))
    (hM : ∀ a i, (M a).deg i = 0) (hN : ∀ b j, (N b).deg j = 0) :
    Strict.NoNegHomQ U V :=
  (FoamCat.qTransferData e f hM hN).noNegHom

/-- Reduced matching models furnish negative-degree exactness `Strict.NoNegHomQ` for
`FoamCat.Reduced.dgCatOn`. -/
theorem matchingQTransfer_noNegHom (hT : Transcendental k P.teeVal)
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGCat.DGFunctor C (FoamCat.Reduced.dgCatOn F)}
    {a b : C.Obj → Arc P k E}
    (e : ∀ x, Cx.HEquiv (F (U.obj x)) (matchingCx P (a x)))
    (f : ∀ y, Cx.HEquiv (F (V.obj y)) (matchingCx P (b y))) :
    Strict.NoNegHomQ U V :=
  (MatchingModel.qTransferData hT e f).noNegHom

/-- Every objectwise retraction projection in `MatchingModel.qTransferData` is a bigraded
quasi-isomorphism onto `Arc₀.homComplex`. -/
theorem matchingQTransfer_retract_quasiIso (hT : Transcendental k P.teeVal)
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGCat.DGFunctor C (FoamCat.Reduced.dgCatOn F)}
    {a b : C.Obj → Arc P k E}
    (e : ∀ x, Cx.HEquiv (F (U.obj x)) (matchingCx P (a x)))
    (f : ∀ y, Cx.HEquiv (F (V.obj y)) (matchingCx P (b y)))
    (x y : C.Obj) :
    ((MatchingModel.qTransferData hT e f).retract x y).project.QuasiIso :=
  ((MatchingModel.qTransferData hT e f).retract x y).project_quasiIso

/-- For dg functors out of `Arc₀.dgCat hT` reducing to matching generators, the derived-end
transformation tower has vanishing negative cohomology (`Arc₀.dgCat_isLinear` +
`QTransferData.exists_primitive_of_neg`). -/
theorem matchingQTransfer_neg_acyclic_on_arc (hT : Transcendental k P.teeVal)
    {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGCat.DGFunctor (Arc₀.dgCat (O := E) hT) (FoamCat.Reduced.dgCatOn F)}
    {a b : Arc P k E → Arc P k E}
    (e : ∀ x, Cx.HEquiv (F (U.obj x)) (matchingCx P (a x)))
    (f : ∀ y, Cx.HEquiv (F (V.obj y)) (matchingCx P (b y)))
    {n : ℤ} (hn : n < 0)
    {φ : (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.Tot}
    (hφ : φ ∈ (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.totDeg n)
    (hD : (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.D φ = 0) :
    ∃ ψ ∈ (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.totDeg (n - 1),
      (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.D ψ = φ :=
  (MatchingModel.qTransferData hT e f).exists_primitive_of_neg
    (Arc₀.dgCat_isLinear (E := E) (P := P) hT) hn hφ hD

/-- For dg functors out of `Arc₀.dgCat hT`, vanishing of the projected degree-0 components detects
exactness in the derived-end tower. -/
theorem matchingQTransfer_detect_zero_on_arc (hT : Transcendental k P.teeVal)
    {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGCat.DGFunctor (Arc₀.dgCat (O := E) hT) (FoamCat.Reduced.dgCatOn F)}
    {a b : Arc P k E → Arc P k E}
    (e : ∀ x, Cx.HEquiv (F (U.obj x)) (matchingCx P (a x)))
    (f : ∀ y, Cx.HEquiv (F (V.obj y)) (matchingCx P (b y)))
    {φ : (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.Tot}
    (hφ : φ ∈ (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.totDeg 0)
    (hD : (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.D φ = 0)
    (hp : ∀ x : (Arc₀.dgCat (O := E) hT).grLin.Obj,
      ((MatchingModel.qTransferData hT e f).retract x.1 x.1).project.f (φ 0 x) = 0) :
    ∃ ψ ∈ (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.totDeg (-1),
      (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.D ψ = φ :=
  (MatchingModel.qTransferData hT e f).exists_primitive_of_project_zero
    (Arc₀.dgCat_isLinear (E := E) (P := P) hT) hφ hD hp

/-- Recursive derived-end lifting on `Arc₀.dgCat hT`: any compatible length-`m` (`2 ≤ m`) prefix
extends to a closed degree-0 total transformation preserving the prefix verbatim. -/
theorem matchingQTransfer_extend_on_arc (hT : Transcendental k P.teeVal)
    {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGCat.DGFunctor (Arc₀.dgCat (O := E) hT) (FoamCat.Reduced.dgCatOn F)}
    {a b : Arc P k E → Arc P k E}
    (e : ∀ x, Cx.HEquiv (F (U.obj x)) (matchingCx P (a x)))
    (f : ∀ y, Cx.HEquiv (F (V.obj y)) (matchingCx P (b y)))
    {m : ℕ} (hm : 2 ≤ m)
    (φ₀ : (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.Tot)
    (hdeg : ∀ s < m, φ₀ s ∈
      (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m,
      (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.D φ₀ s = 0) :
    ∀ s, ((MatchingModel.qTransferData hT e f).extend
        (Arc₀.dgCat_isLinear (E := E) (P := P) hT) m φ₀) s ∈
        (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.deg s (0 - (s : ℤ)) ∧
      (Strict.qCoeff (Arc₀.dgCat_isLinear (E := E) (P := P) hT) U V).tower.D
        ((MatchingModel.qTransferData hT e f).extend
          (Arc₀.dgCat_isLinear (E := E) (P := P) hT) m φ₀) s = 0 ∧
      (s < m → ((MatchingModel.qTransferData hT e f).extend
        (Arc₀.dgCat_isLinear (E := E) (P := P) hT) m φ₀) s = φ₀ s) :=
  (MatchingModel.qTransferData hT e f).extend_spec
    (Arc₀.dgCat_isLinear (E := E) (P := P) hT) hm φ₀ hdeg hclosed

/-- The same derived-end recursive lifting holds directly on any matching-family dg category
`matchingDGOn P A` (using `matchingDGOn_isLinear`). -/
theorem matchingQTransfer_extend_on_family (hT : Transcendental k P.teeVal)
    {J I : Type} (A : J → Arc P k E) {F : I → Cx (FoamCat P k E)}
    {U V : DGCat.DGFunctor (matchingDGOn P A) (FoamCat.Reduced.dgCatOn F)}
    {a b : J → Arc P k E}
    (e : ∀ x, Cx.HEquiv (F (U.obj x)) (matchingCx P (a x)))
    (f : ∀ y, Cx.HEquiv (F (V.obj y)) (matchingCx P (b y)))
    {m : ℕ} (hm : 2 ≤ m)
    (φ₀ : (Strict.qCoeff (matchingDGOn_isLinear P A) U V).tower.Tot)
    (hdeg : ∀ s < m, φ₀ s ∈
      (Strict.qCoeff (matchingDGOn_isLinear P A) U V).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m,
      (Strict.qCoeff (matchingDGOn_isLinear P A) U V).tower.D φ₀ s = 0) :
    ∀ s, ((MatchingModel.qTransferData hT e f).extend
        (matchingDGOn_isLinear P A) m φ₀) s ∈
        (Strict.qCoeff (matchingDGOn_isLinear P A) U V).tower.deg s (0 - (s : ℤ)) ∧
      (Strict.qCoeff (matchingDGOn_isLinear P A) U V).tower.D
        ((MatchingModel.qTransferData hT e f).extend
          (matchingDGOn_isLinear P A) m φ₀) s = 0 ∧
      (s < m → ((MatchingModel.qTransferData hT e f).extend
        (matchingDGOn_isLinear P A) m φ₀) s = φ₀ s) :=
  (MatchingModel.qTransferData hT e f).extend_spec
    (matchingDGOn_isLinear P A) hm φ₀ hdeg hclosed

/-! ### 2.4 Bundled Package 2: Single-Crossing Matching DG & Transfer -/

/-- Bundled package uniting `MatchingSingle`, `MatchingDG`, and `MatchingTransfer`:
single-matching complexes, strict inverse dg-equivalences, linearity of `matchingDG` and
`Arc₀.dgCat`, explicit category equivalence `TotalMatching ≌ Arc₀`, deformation-retract
cohomology transfer, and derived-end lifting (Paper F l.1191–1212, 1334–1354). -/
structure MatchingSingleDGTransferPackage
    (E : Type) [Fintype E] [DecidableEq E]
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (hT : Transcendental k P.teeVal) where
  /-- Single-matching quantum summands vanish in differential and identify with `Arc₀.homDeg`. -/
  singleSummandEquiv : ∀ (a b : Arc P k E) (q : ℤ),
    (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).V ≃ₗ[k]
      Arc₀.homDeg hT a b q
  /-- Forward and backward dg functors between `matchingDG` and `Arc₀.dgCat` are strictly inverse
  quasi-fully-faithful equivalences. -/
  dg_strict_inverse :
    (toArcDG (E := E) P hT).IsQuasiFullyFaithful ∧
    (fromArcDG (E := E) P hT).IsQuasiFullyFaithful ∧
    (∀ (a b : Arc P k E), (homInv P hT a b).comp (homMap P hT a b) =
      GComplex.Hom.id (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b))) ∧
    (∀ (a b : Arc P k E), (homMap P hT a b).comp (homInv P hT a b) =
      GComplex.Hom.id (Arc₀.homComplex hT a b))
  /-- Both `matchingDG` and `Arc₀.dgCat` are linear dg categories. -/
  dg_linearity :
    (matchingDG (k := k) (E := E) P).IsLinear ∧ (Arc₀.dgCat (O := E) (P := P) hT).IsLinear
  /-- `TotalMatching ≌ Arc₀` is a `k`-linear category equivalence with strict inverse
  `fromArcFunctor`. -/
  total_equivalence :
    Nonempty (TotalMatching (k := k) (E := E) P ≌ Arc₀ P k E) ∧
    (∀ {X Y : TotalMatching (k := k) (E := E) P} (f : X ⟶ Y),
      (fromArcFunctor P hT).map ((toArcFunctor P hT).map f) = f) ∧
    (∀ {X Y : Arc₀ P k E} (f : X ⟶ Y),
      (toArcFunctor P hT).map ((fromArcFunctor P hT).map f) = f)
  /-- Bigraded cohomology of reduced Hom complexes between complexes reducing to matching
  generators concentrates in `h = 0` and agrees with `Arc₀.homDeg`. -/
  retract_cohomology :
    (∀ {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
      (_e : Cx.HEquiv K (matchingCx P a)) (_f : Cx.HEquiv L (matchingCx P b)) (q : ℤ),
      Nonempty ((FoamCat.Reduced.homComplex K L).Hdeg 0 q ≃ₗ[k] Arc₀.homDeg hT a b q)) ∧
    (∀ {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
      (_e : Cx.HEquiv K (matchingCx P a)) (_f : Cx.HEquiv L (matchingCx P b))
      {h : ℤ}, h ≠ 0 → ∀ q : ℤ, (FoamCat.Reduced.homComplex K L).Hdeg h q = ⊥)
  /-- Matching reductions supply `Strict.NoNegHomQ` on any dg category `C`. -/
  transfer_noNegHom :
    ∀ {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
      {U V : DGCat.DGFunctor C (FoamCat.Reduced.dgCatOn F)}
      {a b : C.Obj → Arc P k E}
      (_e : ∀ x, Cx.HEquiv (F (U.obj x)) (matchingCx P (a x)))
      (_f : ∀ y, Cx.HEquiv (F (V.obj y)) (matchingCx P (b y))),
      Strict.NoNegHomQ U V

/-- Constructive builder for `MatchingSingleDGTransferPackage`. -/
def MatchingSingleDGTransferPackage.build (hT : Transcendental k P.teeVal) :
    MatchingSingleDGTransferPackage E R k P hT where
  singleSummandEquiv := fun a b q => singleArcEquiv P hT a b q
  dg_strict_inverse :=
    ⟨toArcDG_quasiFullyFaithful P hT,
     fromArcDG_quasiFullyFaithful P hT,
     fun a b => homInv_comp_homMap P hT a b,
     fun a b => homMap_comp_homInv P hT a b⟩
  dg_linearity := ⟨matchingDG_isLinear P, Arc₀.dgCat_isLinear hT⟩
  total_equivalence :=
    ⟨⟨reducedMatchingEquivalence P hT⟩,
     fun f => fromArcFunctor_toArcFunctor_map P hT f,
     fun f => toArcFunctor_fromArcFunctor_map P hT f⟩
  retract_cohomology :=
    ⟨fun e f q => ⟨matchingRetractHdegZeroEquiv P hT e f q⟩,
     fun e f _ hh q => matchingRetract_Hdeg_ne_zero P hT e f hh q⟩
  transfer_noNegHom := fun e f => matchingQTransfer_noNegHom P hT e f

end SingleCrossingDGTransfer

/-! ## Section 3: Lee States, Matching Lee Algebra & Splitting Package -/

section LeeStatesAndSplitting

variable {E F : Type} [Fintype E] [Fintype F]
  {R S k : Type} [CommRing R] [CommRing S] [CommRing k]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]

/-! ### 3.1 Pigment specialization functoriality and exact Lee homotopy detection -/

omit [Fintype E] [Fintype F] [CommRing k] [Algebra k R] [Algebra k S]
  [Invertible (2 : R)] [Invertible (2 : S)] in
/-- Evaluating pigments along the identity ring homomorphism is the identity. -/
theorem pigments_map_id (P : Pigments R) : P.map (RingHom.id R) = P := by
  cases P
  rfl

omit [Fintype E] [Fintype F] [CommRing k] [Algebra k R] [Algebra k S]
  [Invertible (2 : R)] [Invertible (2 : S)] in
/-- Pigment specialization is functorial under composition of ring homomorphisms. -/
theorem pigments_map_comp {T : Type} [CommRing T] (P : Pigments R) (f : R →+* S) (g : S →+* T) :
    (P.map f).map g = P.map (g.comp f) := by
  cases P
  rfl

omit [Fintype E] [Fintype F] in
/-- Evaluating `⅟(2 : R)` along a `k`-algebra map gives `⅟(2 : S)`. -/
theorem map_invOf_two (φ : R →ₐ[k] S) : φ (⅟(2 : R)) = ⅟(2 : S) := by
  symm
  apply invOf_eq_right_inv
  rw [← map_ofNat φ 2, ← map_mul, mul_invOf_self, map_one]

omit [Fintype E] [Fintype F] in
/-- Dot evaluation commutes with pigment specialization. -/
theorem pigments_map_dot (P : Pigments R) (φ : R →ₐ[k] S) (p : E) (σ : E → Bool) :
    φ (P.dot p σ) = (P.map φ.toRingHom).dot p σ := by
  simp only [Pigments.dot, map_mul, map_pow, map_invOf_two φ]
  rfl

omit [Fintype F] [Invertible (2 : R)] [Invertible (2 : S)] in
/-- Seam normalization `P.theta` commutes with pigment specialization. -/
theorem pigments_map_theta (P : Pigments R) (φ : R →ₐ[k] S) (σ : E → Bool) :
    φ (P.theta σ) = (P.map φ.toRingHom).theta σ := by
  simp only [Pigments.theta, map_prod]
  rfl

omit [Fintype F] [Invertible (2 : R)] [Invertible (2 : S)] in
/-- Encoding commutes entrywise with pigment specialization. -/
theorem encode_map_specialize (P : Pigments R) (φ : R →ₐ[k] S) (f : ColFun E R) :
    (encode (k := k) P f).map φ = encode (k := k) (P.map φ.toRingHom) (fun σ => φ (f σ)) := by
  classical
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp only [Matrix.map_apply, encode_apply, Matrix.diagonal_apply_eq, Pi.mul_apply, map_mul,
      pigments_map_theta P φ]
  · simp [encode_apply, h]

omit [Fintype F] [Invertible (2 : R)] [Invertible (2 : S)] in
/-- Normalized decoding commutes with pigment specialization. -/
theorem decode_map_specialize (P : Pigments R) (φ : R →ₐ[k] S)
    (M : Matrix (E → Bool) (E → Bool) R) (σ : E → Bool) :
    φ (decode (k := k) P M σ) = decode (k := k) (P.map φ.toRingHom) (M.map φ) σ := by
  simp only [decode_apply, Pi.mul_apply, Matrix.diag_apply, Matrix.map_apply, map_mul,
    P.map_lam φ]

omit [Fintype F] in
/-- Specializing a matching foam object preserves its web and shift. -/
theorem specialize_obj_matching [DecidableEq E] (P : Pigments R) (φ : R →ₐ[k] S)
    (a : Arc P k E) (n : ℤ) :
    (FoamCat.specialize P φ).obj (obj P a n) =
      obj (P.map φ.toRingHom) (⟨a.perm⟩ : Arc (P.map φ.toRingHom) k E) n := rfl

omit [Fintype F] in
/-- Evaluating `decodeHom` along `φ` equals decoding the specialized foam morphism. -/
theorem decodeHom_specialize_val [DecidableEq E] (P : Pigments R) (φ : R →ₐ[k] S)
    (a b : Arc P k E) (n m : ℤ) (f : obj P a n ⟶ obj P b m) (σ : E → Bool) :
    φ ((decodeHom P a b n m f).val σ) =
      (decodeHom (P.map φ.toRingHom) ⟨a.perm⟩ ⟨b.perm⟩ n m
        ((FoamCat.specialize P φ).map f)).val σ := by
  rw [decodeHom_val, decodeHom_val]
  exact decode_map_specialize P φ f.val σ

omit [Fintype F] in
/-- At the Lee parameter, vanishing of a homogeneous matching foam is detected exactly by its
unfiltered specialization reading. -/
theorem readSpecialization_matching_eq_zero_iff [DecidableEq E] (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S))
    (a b : Arc P k E) (n m : ℤ) (f : obj P a n ⟶ obj P b m) :
    (FoamCat.readSpecialization P φ).map f = 0 ↔ f = 0 := by
  constructor
  · intro h
    exact readSpecialization_matching_injective P φ hT hLee hScalar a b n m
      (h.trans ((FoamCat.readSpecialization P φ).map_zero (X := obj P a n) (Y := obj P b m)).symm)
  · rintro rfl
    exact (FoamCat.readSpecialization P φ).map_zero (X := obj P a n) (Y := obj P b m)

omit [Fintype E] [Fintype F] in
/-- Forward direction of Lee homotopy comparison: any equivariant chain homotopy maps to a chain
homotopy after Lee specialization. -/
theorem homotopic_to_lee (P : Pigments R) (φ : R →ₐ[k] S) {C : Type}
    {K L : Cx (FoamCat P k C)} {f g : K ⟶ L} (h : Cx.Homotopic f g) :
    Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
      ((Cx.map (FoamCat.readSpecialization P φ)).map g) :=
  h.map (FoamCat.readSpecialization P φ)

omit [Fintype F] in
/-- **Exact Lee homotopy detection (`↔`)**: when `K` and `L` reduce to shifted single matching
generators, two equivariant chain maps `f, g : K ⟶ L` are chain-homotopic if and only if their
unfiltered Lee specializations are chain-homotopic (Paper F l.1341–1354). -/
theorem homotopic_iff_lee [DecidableEq E] (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S))
    {K L : Cx (FoamCat P k E)} (a b : Arc P k E) (n m : ℤ)
    (e : Cx.HEquiv K (Cx.single (obj P a n) 0))
    (e' : Cx.HEquiv L (Cx.single (obj P b m) 0)) (f g : K ⟶ L) :
    Cx.Homotopic f g ↔
      Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
        ((Cx.map (FoamCat.readSpecialization P φ)).map g) :=
  ⟨homotopic_to_lee P φ, homotopic_of_lee P φ hT hLee hScalar a b n m e e' f g⟩

omit [Fintype F] in
/-- A Lee homotopy lifts not only to an equivariant homotopy over the polynomial parameter, but
also descends to a homotopy in the reduced `T = 0` foam complex category (Paper F l.1383). -/
theorem homotopic_reduced_of_lee [DecidableEq E] (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S))
    {K L : Cx (FoamCat P k E)} (a b : Arc P k E) (n m : ℤ)
    (e : Cx.HEquiv K (Cx.single (obj P a n) 0))
    (e' : Cx.HEquiv L (Cx.single (obj P b m) 0)) (f g : K ⟶ L)
    (h : Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
      ((Cx.map (FoamCat.readSpecialization P φ)).map g)) :
    Cx.Homotopic ((Cx.map (FoamCat₀.reduce P k E)).map f)
      ((Cx.map (FoamCat₀.reduce P k E)).map g) :=
  (homotopic_of_lee P φ hT hLee hScalar a b n m e e' f g h).map (FoamCat₀.reduce P k E)

omit [Fintype F] in
/-- Under matching reductions, Lee homotopy of `f, g` is equivalent to strict equality of the
compressed matching maps `e.inv ≫ f ≫ e'.hom = e.inv ≫ g ≫ e'.hom`. -/
theorem compressed_eq_iff_lee [DecidableEq E] (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S))
    {K L : Cx (FoamCat P k E)} (a b : Arc P k E) (n m : ℤ)
    (e : Cx.HEquiv K (Cx.single (obj P a n) 0))
    (e' : Cx.HEquiv L (Cx.single (obj P b m) 0)) (f g : K ⟶ L) :
    e.inv ≫ f ≫ e'.hom = e.inv ≫ g ≫ e'.hom ↔
      Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
        ((Cx.map (FoamCat.readSpecialization P φ)).map g) := by
  constructor
  · intro heq
    have hf : Cx.Homotopic (e.hom ≫ (e.inv ≫ f ≫ e'.hom) ≫ e'.inv) f := by
      have hl : Cx.Homotopic (e.hom ≫ (e.inv ≫ f ≫ e'.hom) ≫ e'.inv)
          (f ≫ e'.hom ≫ e'.inv) := by
        simpa only [Category.assoc, Category.id_comp] using
          e.hom_inv.comp_left (f ≫ e'.hom ≫ e'.inv)
      have hr : Cx.Homotopic (f ≫ e'.hom ≫ e'.inv) f := by
        simpa only [Category.assoc, Category.comp_id] using e'.hom_inv.comp_right f
      exact hl.trans hr
    have hg : Cx.Homotopic (e.hom ≫ (e.inv ≫ g ≫ e'.hom) ≫ e'.inv) g := by
      have hl : Cx.Homotopic (e.hom ≫ (e.inv ≫ g ≫ e'.hom) ≫ e'.inv)
          (g ≫ e'.hom ≫ e'.inv) := by
        simpa only [Category.assoc, Category.id_comp] using
          e.hom_inv.comp_left (g ≫ e'.hom ≫ e'.inv)
      have hr : Cx.Homotopic (g ≫ e'.hom ≫ e'.inv) g := by
        simpa only [Category.assoc, Category.comp_id] using e'.hom_inv.comp_right g
      exact hl.trans hr
    exact homotopic_to_lee P φ
      (hf.symm.trans ((Cx.Homotopic.of_eq (congrArg (fun u => e.hom ≫ u ≫ e'.inv) heq)).trans hg))
  · exact compressed_eq_of_lee P φ hT hLee hScalar a b n m e e' f g

/-! ### 3.2 Split closures, polynomial coordinates, and tensor factorization -/

omit [CommRing R] [CommRing S] [CommRing k] [Algebra k R] [Algebra k S]
  [Invertible (2 : R)] [Invertible (2 : S)] in
/-- The undotted degree is additive across disjoint union of permutations. -/
theorem undottedDegree_sumCongr (π : Perm E) (ρ : Perm F) :
    undottedDegree (Perm.sumCongr π ρ) = undottedDegree π + undottedDegree ρ := by
  simp only [undottedDegree, Perm.orbitCount_sumCongr, Fintype.card_sum, Nat.cast_add]
  omega

omit [CommRing S] [CommRing k] [Algebra k R] [Algebra k S]
  [Invertible (2 : R)] [Invertible (2 : S)] in
/-- The undotted degree of a split closure equals the sum of the two undotted degrees. -/
theorem undottedDegree_sumArc (P : Pigments R) (a b : Arc P k E) (c d : Arc P k F) :
    undottedDegree ((sumArc P b d).perm⁻¹ * (sumArc P a c).perm) =
      undottedDegree (b.perm⁻¹ * a.perm) + undottedDegree (d.perm⁻¹ * c.perm) := by
  rw [sumArc_relativePerm, undottedDegree_sumCongr]

omit [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- Monomial quantum degree is additive across the split closure basis, uniting `MatchingFibre`
and `MatchingSplit`. -/
theorem monomialDegree_sumArc (P : Pigments R) (a b : Arc P k E) (c d : Arc P k F)
    (j l : ℕ)
    (U : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))))
    (V : Finset (Quotient (Perm.SameCycle.setoid (d.perm⁻¹ * c.perm)))) :
    let e := Equiv.cast (congrArg (fun τ => Finset (Quotient (Perm.SameCycle.setoid τ)))
      (sumArc_relativePerm P a b c d).symm)
    monomialDegree P (sumArc P a c) (sumArc P b d)
        (j + l, e ((Pigments.splitDotSets (b.perm⁻¹ * a.perm) (d.perm⁻¹ * c.perm)).symm (U, V))) =
      monomialDegree P a b (j, U) + monomialDegree P c d (l, V) := by
  classical
  intro e
  simp only [monomialDegree, Fintype.card_sum, circles_sumArc]
  have hcast : ∀ {α β : Type} (h : α = β) (s : Finset α),
      (Equiv.cast (congrArg Finset h) s).card = s.card := by
    rintro α β rfl s
    rfl
  have hcard : (e ((Pigments.splitDotSets (b.perm⁻¹ * a.perm)
      (d.perm⁻¹ * c.perm)).symm (U, V))).card = U.card + V.card := by
    refine (hcast (congrArg (fun τ => Quotient (Perm.SameCycle.setoid τ))
      (sumArc_relativePerm P a b c d).symm) _).trans ?_
    change ((Perm.sameCycleQuotientSumCongrEquiv (b.perm⁻¹ * a.perm)
      (d.perm⁻¹ * c.perm)).symm.finsetCongr (U.disjSum V)).card = U.card + V.card
    simp [Equiv.finsetCongr_apply, Finset.card_disjSum]
  rw [hcard]
  push_cast
  omega

omit [CommRing S] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)] in
/-- Disjoint union of encoded arc functions equals the encoding of their pointwise tensor
product. -/
theorem encode_tmul (P : Pigments R) (f : ColFun E R) (g : ColFun F R) :
    Web.tmul (encode (k := k) P f) (encode (k := k) P g) =
      encode (k := k) P (fun σ : E ⊕ F → Bool => f (σ ∘ Sum.inl) * g (σ ∘ Sum.inr)) := by
  classical
  ext σ τ
  by_cases h : σ = τ
  · subst h
    have htheta : P.theta σ = P.theta (σ ∘ Sum.inl) * P.theta (σ ∘ Sum.inr) := by
      simp [Pigments.theta, Fintype.prod_sum_type]
    simp only [Web.tmul_apply, encode_apply, Matrix.diagonal_apply_eq, Pi.mul_apply, htheta]
    ring
  · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
      by_contra hboth
      push Not at hboth
      apply h
      funext x
      cases x with
      | inl e => exact congrFun hboth.1 e
      | inr f' => exact congrFun hboth.2 f'
    simp only [Web.tmul_apply, encode_apply, Matrix.diagonal_apply_ne _ h]
    rcases hne with hl | hr
    · rw [Matrix.diagonal_apply_ne _ hl, zero_mul]
    · rw [Matrix.diagonal_apply_ne _ hr, mul_zero]

omit [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- Pointwise tensor product of homogeneous arc functions preserves `arcDegree` and adds quantum
degrees, uniting `MatchingGenerators`, `MatchingSpanning`, and `MatchingSplit`. -/
theorem arcDegree_tmul_mem (P : Pigments R)
    {a b : Arc P k E} {c d : Arc P k F} {d₁ d₂ : ℤ} {f : ColFun E R} {g : ColFun F R}
    (hf : f ∈ arcDegree P a b d₁) (hg : g ∈ arcDegree P c d d₂) :
    (fun σ : E ⊕ F → Bool => f (σ ∘ Sum.inl) * g (σ ∘ Sum.inr)) ∈
      arcDegree P (sumArc P a c) (sumArc P b d) (d₁ + d₂) := by
  classical
  let M := arcToFoam P a b d₁ ⟨f, hf⟩
  let N := arcToFoam P c d d₂ ⟨g, hg⟩
  have hw1 : (web a.perm).tensor (web c.perm) = web (sumArc P a c).perm := by
    apply Web.ext
    · ext x
      cases x <;> rfl
    · ext x
      cases x <;> rfl
  have hw2 : (web b.perm).tensor (web d.perm) = web (sumArc P b d).perm := by
    apply Web.ext
    · ext x
      cases x <;> rfl
    · ext x
      cases x <;> rfl
  have htmul : IsFoam P k (web (sumArc P a c).perm) (web (sumArc P b d).perm) (d₁ + d₂)
      (Web.tmul M.val N.val) := by
    rw [← hw1, ← hw2]
    exact M.property.tmul N.property
  have hd := decode_mem_arcDegree P (sumArc P a c) (sumArc P b d) (d₁ + d₂) htmul
  have heq : decode (k := k) P (Web.tmul M.val N.val) =
      (fun σ : E ⊕ F → Bool => f (σ ∘ Sum.inl) * g (σ ∘ Sum.inr)) := by
    funext σ
    rw [decode_tmul P M.val N.val σ]
    simp only [M, N, arcToFoam_val, decode_encode]
  rwa [heq] at hd

omit [Fintype F] [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- Iterating `Arc₀.teeMul` `n` times multiplies polynomial coordinates by `X ^ n`. -/
theorem homPolynomialCoordinates_teeMul_pow (P : Pigments R) (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (n : ℕ) (f : a ⟶ b) :
    P.homPolynomialCoordinates hT _ ((Arc₀.teeMul a b ^ n) f) =
      (X ^ n : k[X]) • P.homPolynomialCoordinates hT _ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change P.homPolynomialCoordinates hT _ (Arc₀.teeMul a b ((Arc₀.teeMul a b ^ n) f)) = _
    rw [homPolynomialCoordinates_teeMul P hT a b, ih, smul_smul, pow_succ']

open Classical in
omit [CommRing R] [CommRing S] [CommRing k] [Algebra k R] [Algebra k S]
  [Invertible (2 : R)] [Invertible (2 : S)] in
/-- Cardinality of the dotted-circle index set factors multiplicatively across a split closure. -/
theorem splitDotSets_card (π : Perm E) (ρ : Perm F) :
    Fintype.card (Finset (Quotient (Perm.SameCycle.setoid (Perm.sumCongr π ρ)))) =
      2 ^ TauCeti.orbitCount π * 2 ^ TauCeti.orbitCount ρ := by
  rw [Fintype.card_congr (Pigments.splitDotSets π ρ), Fintype.card_prod,
    Fintype.card_finset, Fintype.card_finset, TauCeti.orbitCount_def, TauCeti.orbitCount_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

omit [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- Explicit `k`-linear tensor equivalence identifying the `k[X]`-tensor product of polynomial
coordinates of two matching Hom modules with the split-closure matching Hom `sumArc P a c ⟶
sumArc P b d`. -/
def splitArcPolynomialEquiv (P : Pigments R) (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (c d : Arc P k F) :
    ((Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) →₀ k[X]) ⊗[k[X]]
      (Finset (Quotient (Perm.SameCycle.setoid (d.perm⁻¹ * c.perm))) →₀ k[X])) ≃ₗ[k]
        (sumArc P a c ⟶ sumArc P b d) :=
  ((Pigments.splitPolynomialTensor k (b.perm⁻¹ * a.perm) (d.perm⁻¹ * c.perm)).restrictScalars
    k).trans ((P.homPolynomialCoordinates hT
      (Perm.sumCongr (b.perm⁻¹ * a.perm) (d.perm⁻¹ * c.perm))).symm.trans
      (LinearEquiv.ofEq _ _ (by rw [sumArc_relativePerm])))

/-! ### 3.3 Lee state basis, canonical `2^c` rank formula, and Künneth naturality square -/

omit [Fintype F] [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- **Canonical Lee state rank formula**: at the Lee parameter `P.teeVal = 1` with injective
ground map, the generated state module `P.homSub k π` is free of rank `2 ^ c(π)`. -/
theorem leeBasis_finrank [Nontrivial k] (P : Pigments R)
    (h : P.teeVal = 1) (inj : Function.Injective (algebraMap k R)) (π : Perm E) :
    Module.finrank k (P.homSub k π) = 2 ^ TauCeti.orbitCount π := by
  classical
  rw [Module.finrank_eq_card_basis (P.leeBasis h inj π), Fintype.card_finset,
    TauCeti.orbitCount_def, Nat.card_eq_fintype_card]

omit [Fintype F] [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- On a relative matching permutation, the Lee state module has exact rank `2 ^ c(a, b)`. -/
theorem leeBasis_finrank_arc [Nontrivial k] (P : Pigments R)
    (h : P.teeVal = 1) (inj : Function.Injective (algebraMap k R)) (a b : Arc P k E) :
    Module.finrank k (P.homSub k (b.perm⁻¹ * a.perm)) = 2 ^ Arc₀.circles a b := by
  rw [leeBasis_finrank P h inj, TauCeti.orbitCount_def, Arc₀.circles_eq_natCard]

omit [Fintype E] [Fintype F] [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- The generated empty Lee state space has exact rank `1`. -/
theorem leeVacuumLine_finrank [Nontrivial k] (P : Pigments R)
    (h : P.teeVal = 1) (inj : Function.Injective (algebraMap k R)) :
    Module.finrank k (P.homSub k (1 : Perm Empty)) = 1 := by
  rw [LinearEquiv.finrank_eq (P.leeVacuumLine h inj), Module.finrank_self]

omit [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- The Lee state rank is multiplicative under disjoint union of closed resolutions. -/
theorem leeSplit_finrank [Nontrivial k] (P : Pigments R)
    (h : P.teeVal = 1) (inj : Function.Injective (algebraMap k R))
    (π : Perm E) (ρ : Perm F) :
    Module.finrank k (P.homSub k (Perm.sumCongr π ρ)) =
      Module.finrank k (P.homSub k π) * Module.finrank k (P.homSub k ρ) := by
  rw [leeBasis_finrank P h inj, leeBasis_finrank P h inj, leeBasis_finrank P h inj,
    Perm.orbitCount_sumCongr, pow_add]

omit [Fintype E] [Fintype F] in
/-- Composing foam specialization with the closed Lee-state functor yields an additive functor
from equivariant closed foams to `ModuleCat k`. -/
def specializedLeeStates (P : Pigments R) (φ : R →ₐ[k] S) (hLee : φ P.teeVal = 1) :
    FoamCat P k Empty ⥤ ModuleCat k :=
  FoamCat.specialize (B := Empty) P φ ⋙
    FoamCat.leeStates (P := P.map φ.toRingHom) (by rw [P.map_teeVal φ, hLee])

instance specializedLeeStates_additive (P : Pigments R) (φ : R →ₐ[k] S) (hLee : φ P.teeVal = 1) :
    (specializedLeeStates P φ hLee).Additive :=
  inferInstanceAs ((FoamCat.specialize P φ ⋙ FoamCat.leeStates _).Additive)

omit [Fintype E] [Fintype F] [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- At the Lee parameter `P.teeVal = 1`, the local three-dotted sphere `tee_mul` acts identically
on `FoamCat.leeStates`. -/
theorem leeStates_tee_mul_eq (P : Pigments R) (h : P.teeVal = 1)
    {X Y : FoamCat P k Empty} (f : X ⟶ Y) :
    let Y' : FoamCat P k Empty := ⟨Y.E, Y.web, Y.shift + 4⟩
    let tf : X ⟶ Y' := ⟨P.teeVal • f.val, (f.property.tee_mul P).of_eq (show
      (Y.shift - X.shift) + 4 = (Y.shift + 4) - X.shift by omega)⟩
    ((FoamCat.leeStates (k := k) h).map tf).hom = ((FoamCat.leeStates (k := k) h).map f).hom := by
  intro Y' tf
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext σ
  change Matrix.vecMul x.val (P.teeVal • f.val) σ = Matrix.vecMul x.val f.val σ
  rw [h, one_smul]

omit [Fintype E] [Fintype F] [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- Evaluating a closed vacuum foam via `FoamCat.leeStates` on the undotted vacuum basis element
`P.leeBasis h inj 1 ∅` extracts its unique matrix row. -/
theorem leeStates_vacuum_row (P : Pigments R) (h : P.teeVal = 1)
    (inj : Function.Injective (algebraMap k R))
    {Y : FoamCat P k Empty} (f : emptyObj P ⟶ Y) (σ : Y.E → Bool) :
    (((FoamCat.leeStates (k := k) h).map f) (P.leeBasis h inj (1 : Perm Empty) ∅)).val σ =
      f.val (fun x => nomatch x) σ := by
  change (∑ τ : Empty → Bool, (P.leeBasis h inj (1 : Perm Empty) ∅).val τ * f.val τ σ) = _
  rw [Finset.sum_eq_single (fun x : Empty => nomatch x)]
  · have h1 : (P.leeBasis h inj (1 : Perm Empty) ∅).val (fun x : Empty => nomatch x) = 1 := by
      rw [P.leeBasis_apply]
      simp [Pigments.dotted, Pigments.lam]
    rw [h1, one_mul]
    exact congrArg (fun τ => f.val τ σ) (funext fun x => nomatch x)
  · intro τ _ hne
    exact (hne (Subsingleton.elim _ _)).elim
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

omit [CommRing S] [Algebra k S] [Invertible (2 : S)] in
/-- **Künneth naturality square for closed Lee states**: the split isomorphism `P.leeSplit`
intertwines the disjoint-union action `stateAction (Web.tmul f g)` with the tensor product of
individual `FoamCat.leeStates` actions on `X₁ ⟶ Y₁` and `X₂ ⟶ Y₂` (Paper F l.1272–1283,
1348–1352). -/
theorem leeStates_tmul_naturality (P : Pigments R) (h : P.teeVal = 1)
    (inj : Function.Injective (algebraMap k R))
    {X₁ Y₁ X₂ Y₂ : FoamCat P k Empty} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (t : P.homSub k X₁.web.next ⊗[k] P.homSub k X₂.web.next) :
    stateAction (k := k) (Web.tmul f.val g.val)
        (P.leeSplit h inj X₁.web.next X₂.web.next t).val =
      (P.leeSplit h inj Y₁.web.next Y₂.web.next
        (TensorProduct.map ((FoamCat.leeStates (k := k) h).map f).hom
          ((FoamCat.leeStates (k := k) h).map g).hom t)).val := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    funext σ
    have hsplit : (P.leeSplit h inj X₁.web.next X₂.web.next (x ⊗ₜ[k] y)).val =
        fun s => x.val (s ∘ Sum.inl) * y.val (s ∘ Sum.inr) :=
      funext (P.leeSplit_tmul h inj X₁.web.next X₂.web.next x y)
    rw [hsplit, stateAction_tmul, TensorProduct.map_tmul,
      P.leeSplit_tmul h inj Y₁.web.next Y₂.web.next]
    rfl
  | add t₁ t₂ ih₁ ih₂ =>
    have hL : (P.leeSplit h inj X₁.web.next X₂.web.next (t₁ + t₂)).val =
        (P.leeSplit h inj X₁.web.next X₂.web.next t₁).val +
          (P.leeSplit h inj X₁.web.next X₂.web.next t₂).val := by
      rw [map_add]; rfl
    have hR : (P.leeSplit h inj Y₁.web.next Y₂.web.next
        (TensorProduct.map ((FoamCat.leeStates (k := k) h).map f).hom
          ((FoamCat.leeStates (k := k) h).map g).hom (t₁ + t₂))).val =
        (P.leeSplit h inj Y₁.web.next Y₂.web.next
          (TensorProduct.map ((FoamCat.leeStates (k := k) h).map f).hom
            ((FoamCat.leeStates (k := k) h).map g).hom t₁)).val +
        (P.leeSplit h inj Y₁.web.next Y₂.web.next
          (TensorProduct.map ((FoamCat.leeStates (k := k) h).map f).hom
            ((FoamCat.leeStates (k := k) h).map g).hom t₂)).val := by
      rw [map_add, map_add]; rfl
    rw [hL, map_add, ih₁, ih₂, hR]

/-! ### 3.4 Bundled Package 3: Lee States, Matching Lee Algebra & Splitting -/

/-- Bundled package uniting `MatchingLee`, `MatchingSplit`, and `LeeStates`: pigment
specialization, exact `↔` Lee homotopy detection, split-closure degree additivity and tensor
factorization, canonical `2^c` Lee ranks, and the Künneth naturality square
(Paper F l.1272–1283, 1294–1306, 1341–1354). -/
structure LeeStatesSplittingPackage
    (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (R S k : Type) [CommRing R] [CommRing S] [CommRing k] [Nontrivial k]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S)) where
  /-- Specialized pigments satisfy `teeVal = 1`. -/
  specialized_tee : (P.map φ.toRingHom).teeVal = 1
  /-- Reading homogeneous matching foams at the Lee parameter is injective. -/
  lee_matching_injective : ∀ (a b : Arc P k E) (n m : ℤ),
    Function.Injective ((FoamCat.readSpecialization P φ).map : (obj P a n ⟶ obj P b m) → _)
  /-- Exact `↔` Lee homotopy detection for complexes reducing to shifted matching generators. -/
  lee_homotopy_iff : ∀ {K L : Cx (FoamCat P k E)} (a b : Arc P k E) (n m : ℤ)
    (_e : Cx.HEquiv K (Cx.single (obj P a n) 0))
    (_e' : Cx.HEquiv L (Cx.single (obj P b m) 0)) (f g : K ⟶ L),
    Cx.Homotopic f g ↔
      Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
        ((Cx.map (FoamCat.readSpecialization P φ)).map g)
  /-- Split closure adds circle counts and undotted degrees. -/
  split_invariants : ∀ (a b : Arc P k E) (c d : Arc P k F),
    Arc₀.circles (sumArc P a c) (sumArc P b d) = Arc₀.circles a b + Arc₀.circles c d ∧
    undottedDegree ((sumArc P b d).perm⁻¹ * (sumArc P a c).perm) =
      undottedDegree (b.perm⁻¹ * a.perm) + undottedDegree (d.perm⁻¹ * c.perm)
  /-- Polynomial-coordinate tensor equivalence on every split closure. -/
  splitTensorEquiv : ∀ (a b : Arc P k E) (c d : Arc P k F),
    ((Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) →₀ k[X]) ⊗[k[X]]
      (Finset (Quotient (Perm.SameCycle.setoid (d.perm⁻¹ * c.perm))) →₀ k[X])) ≃ₗ[k]
        (sumArc P a c ⟶ sumArc P b d)
  /-- Canonical `2^c` rank formula for specialized Lee state spaces and vacuum rank `1`. -/
  lee_ranks :
    (∀ (π : Perm E),
      Module.finrank k ((P.map φ.toRingHom).homSub k π) = 2 ^ TauCeti.orbitCount π) ∧
    (Module.finrank k ((P.map φ.toRingHom).homSub k (1 : Perm Empty)) = 1) ∧
    (∀ (π : Perm E) (ρ : Perm F),
      Module.finrank k ((P.map φ.toRingHom).homSub k (Perm.sumCongr π ρ)) =
        Module.finrank k ((P.map φ.toRingHom).homSub k π) *
          Module.finrank k ((P.map φ.toRingHom).homSub k ρ))
  /-- Künneth naturality square intertwining `stateAction ∘ Web.tmul` with `leeSplit` on
  specialized closed foams. -/
  kunneth_naturality :
    ∀ {X₁ Y₁ X₂ Y₂ : FoamCat (P.map φ.toRingHom) k Empty} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
      (t : (P.map φ.toRingHom).homSub k X₁.web.next ⊗[k]
        (P.map φ.toRingHom).homSub k X₂.web.next),
      stateAction (k := k) (Web.tmul f.val g.val)
          ((P.map φ.toRingHom).leeSplit (by rw [P.map_teeVal φ, hLee]) hScalar
            X₁.web.next X₂.web.next t).val =
        ((P.map φ.toRingHom).leeSplit (by rw [P.map_teeVal φ, hLee]) hScalar
          Y₁.web.next Y₂.web.next
          (TensorProduct.map
            ((FoamCat.leeStates (k := k) (by rw [P.map_teeVal φ, hLee])).map f).hom
            ((FoamCat.leeStates (k := k) (by rw [P.map_teeVal φ, hLee])).map g).hom t)).val

/-- Constructive builder for `LeeStatesSplittingPackage`. -/
def LeeStatesSplittingPackage.build [DecidableEq E] [DecidableEq F] [Nontrivial k]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S)) :
    LeeStatesSplittingPackage E F R S k P φ hT hLee hScalar where
  specialized_tee := by rw [P.map_teeVal φ, hLee]
  lee_matching_injective := fun a b n m =>
    readSpecialization_matching_injective P φ hT hLee hScalar a b n m
  lee_homotopy_iff := fun a b n m e e' f g =>
    homotopic_iff_lee P φ hT hLee hScalar a b n m e e' f g
  split_invariants := fun a b c d =>
    ⟨circles_sumArc P a b c d, undottedDegree_sumArc P a b c d⟩
  splitTensorEquiv := fun a b c d => splitArcPolynomialEquiv P hT a b c d
  lee_ranks :=
    ⟨fun π => leeBasis_finrank (P.map φ.toRingHom) (by rw [P.map_teeVal φ, hLee]) hScalar π,
     leeVacuumLine_finrank (P.map φ.toRingHom) (by rw [P.map_teeVal φ, hLee]) hScalar,
     fun π ρ => leeSplit_finrank (P.map φ.toRingHom) (by rw [P.map_teeVal φ, hLee]) hScalar π ρ⟩
  kunneth_naturality := fun f g t =>
    leeStates_tmul_naturality (P.map φ.toRingHom) (by rw [P.map_teeVal φ, hLee]) hScalar f g t

end LeeStatesAndSplitting

/-! ## Section 4: Matching Bend, Reduced Bend, Bend Homology & Arc Bend Package -/

section MatchingReducedArcBend

/-! ### 4.1 Specialization coherence of `bendFoam` / `bendEntry` and Lee-bend homotopy detection -/

section BendAndLee

variable {R S k : Type} [CommRing R] [CommRing S] [CommRing k]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
  {O : Type} [Fintype O] [DecidableEq O] {P : Pigments R} (φ : R →ₐ[k] S)

local notation "Read[" φ "]" => FoamCat.readSpecialization P φ
local notation "EmptyWeb" => (MovieTool.BentMorse.empty (P := P) (k := k) 0)

omit [CommRing S] [Algebra k S] [Invertible (2 : S)] [CommRing k] [Algebra k R]
  [Invertible (2 : R)] in
/-- The rounded matching object of `MatchingBend` coincides definitionally with `roundedObj _ _ 0`
of `ReducedBend`. -/
theorem roundedMatching_eq_roundedObj (a b : Arc P k O) :
    roundedMatching a b = roundedObj P a b 0 := rfl

/-- Opening after closing restores every supported matching arrow. -/
@[simp] theorem unbendEntry_bendEntry (a b : Arc P k O) (n m : ℤ)
    (f : Read[φ].obj (obj P a n) ⟶ Read[φ].obj (obj P b m)) :
    unbendEntry φ a b n m (bendEntry φ a b n m f) = f :=
  (bendEntryEquiv φ a b n m).symm_apply_apply f

/-- `bendEntry` is bijective on every specialized matching Hom module. -/
theorem bendEntry_bijective (a b : Arc P k O) (n m : ℤ) :
    Function.Bijective (bendEntry φ a b n m) :=
  (bendEntryEquiv φ a b n m).bijective

/-- **Integral-to-Lee bend coherence**: specializing the integral closed-cup bend `bendFoam`
entrywise along `φ` produces the exact same matrix as the unfiltered Lee bend `bendEntry` applied
to the specialized matching arrow (uniting `ClosedCup`, `ReducedBend`, `MatchingLee`, and
`MatchingBend`). -/
theorem bendFoam_specialize_eq_bendEntry (a b : Arc P k O) (n m : ℤ)
    (f : obj P a n ⟶ obj P b m) :
    (bendFoam P a b (m - n) f).val.map φ =
      (bendEntry φ a b n m (Read[φ].map f)).val := by
  ext σ τ
  change φ (decode (k := k) P f.val τ) = decode (k := k) (P.map φ.toRingHom) (f.val.map φ) τ
  exact decode_map_specialize P φ f.val τ

/-- The bend of a specialized matching foam lands in the Lee state space of the specialized
rounded web. -/
theorem bendEntry_mem_leeStates_obj (a b : Arc P k O) (n m : ℤ)
    (f : obj P a n ⟶ obj P b m) :
    (bendEntry φ a b n m (Read[φ].map f)).val (fun x => nomatch x) ∈
      (P.map φ.toRingHom).homSub k ((roundedObj P a b 0).web.next) :=
  bendEntry_generated φ a b n m f

/-- `matchingBend` is bijective on specialized Hom homology for every pair of braid reductions
onto flat matching webs. -/
theorem matchingBend_bijective {D E : Diagram P k O} {a b : Arc P k O} {n m : ℤ}
    (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m))) :
    Function.Bijective (matchingBend φ left right) :=
  (matchingBendEquiv φ left right).bijective

/-- Two specialized chain maps between diagrams with matching reductions have the same
`matchingBend` homology class if and only if they are chain-homotopic in `Cx (SupportedCat ...)`. -/
theorem matchingBend_chainClass_eq_iff {D E : Diagram P k O} {a b : Arc P k O} {n m : ℤ}
    (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m)))
    (f g : (Cx.map Read[φ]).obj D.complex ⟶ (Cx.map Read[φ]).obj E.complex) :
    matchingBend φ left right (Cx.chainClass₀ f) =
        matchingBend φ left right (Cx.chainClass₀ g) ↔
      Cx.Homotopic f g := by
  constructor
  · intro h
    have heq : Cx.chainClass₀ (k := k) f = Cx.chainClass₀ (k := k) g :=
      matchingBend_injective φ left right h
    have hcomp := congrArg (flatEntry φ EmptyWeb (roundedMatching a b)) h
    rw [matchingBend_chainClass, matchingBend_chainClass] at hcomp
    have hentry := bendEntry_injective φ a b n m hcomp
    let eL := left.equiv.map Read[φ]
    let eR := right.equiv.map Read[φ]
    have hmat : (eL.inv ≫ f) ≫ eR.hom = (eL.inv ≫ g) ≫ eR.hom := by
      apply Cx.hom_ext
      funext i j
      cases i
      cases j
      exact hentry
    have hwrap (u : (Cx.map Read[φ]).obj D.complex ⟶ (Cx.map Read[φ]).obj E.complex) :
        Cx.Homotopic (eL.hom ≫ ((eL.inv ≫ u) ≫ eR.hom) ≫ eR.inv) u := by
      have hl : Cx.Homotopic (eL.hom ≫ ((eL.inv ≫ u) ≫ eR.hom) ≫ eR.inv)
          (u ≫ eR.hom ≫ eR.inv) := by
        simpa only [Category.assoc, Category.id_comp] using
          eL.hom_inv.comp_left (u ≫ eR.hom ≫ eR.inv)
      have hr : Cx.Homotopic (u ≫ eR.hom ≫ eR.inv) u := by
        simpa only [Category.assoc, Category.comp_id] using eR.hom_inv.comp_right u
      exact hl.trans hr
    exact (hwrap f).symm.trans
      ((Cx.Homotopic.of_eq (congrArg (fun u => eL.hom ≫ u ≫ eR.inv) hmat)).trans (hwrap g))
  · intro h
    apply (flatEntry φ EmptyWeb (roundedMatching a b)).injective
    rw [matchingBend_chainClass, matchingBend_chainClass]
    apply congrArg (bendEntry φ a b n m)
    let eL := left.equiv.map Read[φ]
    let eR := right.equiv.map Read[φ]
    have hc : Cx.Homotopic ((eL.inv ≫ f) ≫ eR.hom) ((eL.inv ≫ g) ≫ eR.hom) :=
      (h.comp_right eL.inv).comp_left eR.hom
    obtain ⟨H⟩ := hc
    have hleft : ((Cx.map Read[φ]).obj (Diagram.flat (obj P a n)).complex).d = 0 :=
      Cx.mapMat_map_zero Read[φ] _ _
    have hright : ((Cx.map Read[φ]).obj (Diagram.flat (obj P b m)).complex).d = 0 :=
      Cx.mapMat_map_zero Read[φ] _ _
    have hm := H.eq
    rw [hleft, hright, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add] at hm
    exact congrFun (congrFun hm ()) ()

/-- **Lee-Bend Homotopy Detection Theorem**: given equivariant chain maps `f, g : D.complex ⟶
E.complex` between diagrams with braid reductions onto flat matching webs, equality of their
specialized `matchingBend` classes detects chain homotopy both over the polynomial parameter AND
in the reduced `T = 0` foam category (uniting `MatchingBend` and `MatchingLee`). -/
theorem homotopic_of_matchingBend_eq
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S))
    {D E : Diagram P k O} {a b : Arc P k O} {n m : ℤ}
    (left : BraidReduction D (.flat (obj P a n)))
    (right : BraidReduction E (.flat (obj P b m)))
    (f g : D.complex ⟶ E.complex)
    (hb : matchingBend φ left right (Cx.chainClass₀ ((Cx.map Read[φ]).map f)) =
      matchingBend φ left right (Cx.chainClass₀ ((Cx.map Read[φ]).map g))) :
    Cx.Homotopic f g ∧
      Cx.Homotopic ((Cx.map (FoamCat₀.reduce P k O)).map f)
        ((Cx.map (FoamCat₀.reduce P k O)).map g) := by
  have hlee := (matchingBend_chainClass_eq_iff φ left right _ _).mp hb
  have heq := homotopic_of_lee P φ hT hLee hScalar a b n m left.equiv right.equiv f g hlee
  exact ⟨heq, heq.map (FoamCat₀.reduce P k O)⟩

end BendAndLee

/-! ### 4.2 Reduced bend exactness, rounded state-space ranks, and bigraded bend homology -/

section ReducedAndHomologyBend

variable {E : Type} [Fintype E] [DecidableEq E]
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

/-- On an actual homogeneous matching foam representative, `reducedBendHomEquiv` sends the reduced
foam to the reduction of its integral bend `bendFoam`. -/
theorem reducedBendHomEquiv_reduce (a b : Arc P k E) (n m : ℤ) (f : obj P a n ⟶ obj P b m) :
    reducedBendHomEquiv P a b n m ((FoamCat₀.reduce P k E).map f) =
      closedReductionMap P a b (m - n) (bendFoam P a b (m - n) f) := by
  have h1 : (foamReducedHomEquiv P a b n m).symm ((FoamCat₀.reduce P k E).map f) =
      Submodule.Quotient.mk f := by
    apply (foamReducedHomEquiv P a b n m).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change closedReducedHomEquiv P a b (m - n)
    (reducedBendFoamEquiv P a b (m - n)
      ((foamReducedHomEquiv P a b n m).symm ((FoamCat₀.reduce P k E).map f))) = _
  rw [h1]
  rfl

/-- Composing `(reducedHomEquiv).symm` with `reducedBendHomEquiv` identifies `Arc₀.homDeg`
directly with the reduced closed rounded state space at degree shifted by `-|E|`. -/
def arcHomDegEquivClosedReduced (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (n m : ℤ) :
    Arc₀.homDeg hT a b (m - n) ≃ₗ[k]
      ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
        (FoamCat₀.reduce P k Empty).obj (roundedObj P a b ((m - n) - Fintype.card E))) :=
  (reducedHomEquiv P hT a b n m).symm.trans (reducedBendHomEquiv P a b n m)

/-- Exact `k`-rank of the reduced closed rounded state space in quantum degree `q`. -/
theorem closedReducedHom_finrank (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    Module.finrank k
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
          (FoamCat₀.reduce P k Empty).obj (roundedObj P a b q)) =
      Module.finrank k (Arc₀.homDeg hT a b (q + Fintype.card E)) := by
  have he := (arcHomDegEquivClosedReduced P hT a b 0 (q + Fintype.card E)).symm
  have hsub : (q + (Fintype.card E : ℤ)) - 0 - (Fintype.card E : ℤ) = q := by omega
  have hsub0 : (q + (Fintype.card E : ℤ)) - 0 = q + (Fintype.card E : ℤ) := by omega
  rw [hsub, hsub0] at he
  exact LinearEquiv.finrank_eq he

open Classical in
/-- Explicit binomial rank formula for reduced closed rounded state spaces
(Paper F Lemma 2.2, l.1206–1211, 1229–1231). -/
theorem closedReducedHom_finrank_binomial [Nontrivial k] (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (q : ℤ) :
    Module.finrank k
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
          (FoamCat₀.reduce P k Empty).obj (roundedObj P a b q)) =
      ∑ j ∈ (Finset.range (Arc₀.circles a b + 1)).filter
        (fun j : ℕ => q = -(Arc₀.circles a b : ℤ) + 2 * j),
        (Arc₀.circles a b).choose j := by
  rw [closedReducedHom_finrank P hT a b q, Arc₀.finrank_homDeg]
  refine Finset.sum_congr (by
    ext j
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hj, hq⟩ <;> exact ⟨hj, by omega⟩) (fun _ _ => rfl)

/-- At the minimal closed quantum degree `-c(a, b)`, the reduced rounded state space has exact
rank `1` (spanned by the undotted closed cup). -/
theorem closedReducedHom_finrank_min [Nontrivial k] (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) :
    Module.finrank k
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
          (FoamCat₀.reduce P k Empty).obj (roundedObj P a b (-(Arc₀.circles a b : ℤ)))) =
      1 := by
  classical
  rw [closedReducedHom_finrank_binomial P hT a b]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    have hmem := (Finset.mem_filter.mp hj).2
    omega
  · intro h0
    exfalso
    apply h0
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩

/-- `totalBendMap` is bijective on underlying chains. -/
theorem totalBendMap_bijective (a b : Arc P k E) :
    Function.Bijective (totalBendMap P a b).f :=
  (totalBendEquiv P a b).bijective

/-- Explicit bigraded chain inverse to `totalBendMap`. -/
def totalBendInv (a b : Arc P k E) :
    GComplex.Hom ((Diagram.linkComplex (.flat (roundedObj P a b 0))).qshift (Fintype.card E))
      (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)) :=
  (totalBendMap P a b).inverse (totalBendMap_bijective P a b)

/-- Composing `arcBendMap` with `homMap` recovers `totalBendMap` identically on all chains. -/
theorem arcBendMap_comp_homMap_apply (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    (x : (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).V) :
    (arcBendMap P hT a b).f ((homMap P hT a b).f x) = (totalBendMap P a b).f x := by
  change (totalBendMap P a b).f ((homInv P hT a b).f ((homMap P hT a b).f x)) = _
  rw [homInv_homMap]

/-- **Homology bend triangle coherence**: transporting along `homMap` then applying
`arcBendHomology` agrees identically with `matchingBendHomology`. -/
theorem arcBendHomology_comp_homMap (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    (ξ : (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).H) :
    arcBendHomology P hT a b ((homMap P hT a b).mapH ξ) = matchingBendHomology P a b ξ := by
  change (arcBendMap P hT a b).mapH ((homMap P hT a b).mapH ξ) = (totalBendMap P a b).mapH ξ
  rw [← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (fun x => arcBendMap_comp_homMap_apply P hT a b x) ξ

/-- Explicit `k`-linear equivalence on every `(h, q)` cohomology piece induced by
`matchingBendHomology` (shifting quantum degree by `-|E|`). -/
def matchingBendHdegEquiv (a b : Arc P k E) (h q : ℤ) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).Hdeg h q ≃ₗ[k]
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card E) :=
  (LinearEquiv.submoduleMap (matchingBendHomology P a b) _).trans
    (LinearEquiv.ofEq _ _ (matchingBendHomology_grade P a b h q))

/-- Explicit `k`-linear equivalence on every `(h, q)` cohomology piece induced by
`arcBendHomology` (shifting quantum degree by `-|E|`). -/
def arcBendHdegEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) (h q : ℤ) :
    (Arc₀.homComplex hT a b).Hdeg h q ≃ₗ[k]
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card E) :=
  (LinearEquiv.submoduleMap (arcBendHomology P hT a b) _).trans
    (LinearEquiv.ofEq _ _ (arcBendHomology_grade P hT a b h q))

/-- The link-homology complex of a flat rounded matching vanishes off homological degree `0`. -/
theorem roundedLinkComplex_Hdeg_ne_zero (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    {h : ℤ} (hh : h ≠ 0) (q : ℤ) :
    (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h q = ⊥ := by
  have heq := arcBendHomology_grade P hT a b h (q + Fintype.card E)
  rw [add_sub_cancel_right, arcHomComplex_Hdeg_ne_zero P hT a b hh, Submodule.map_bot] at heq
  exact heq.symm

/-- Exact `k`-rank of the `(0, q)` cohomology of a flat rounded matching link complex. -/
theorem roundedLinkComplex_Hdeg_zero_finrank (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (q : ℤ) :
    Module.finrank k ((Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg 0 q) =
      Module.finrank k (Arc₀.homDeg hT a b (q + Fintype.card E)) := by
  have he := (arcBendHdegEquiv P hT a b 0 (q + Fintype.card E)).symm
  rw [add_sub_cancel_right] at he
  exact (LinearEquiv.finrank_eq he).trans (arcHomComplex_Hdeg_zero_finrank P hT a b _)

/-- **Transfer-then-Bend Homology Equivalence**: for arbitrary foam complexes `K, L` with
matching reductions `e : Cx.HEquiv K (matchingCx P a)` and `f : Cx.HEquiv L (matchingCx P b)`,
their reduced Hom homology is canonically isomorphic to the link homology of the flat rounded
matching (bridging `MatchingTransfer`, `MatchingDG`, and `MatchingBendHomology`). -/
def transferThenBendHEquiv (hT : Transcendental k P.teeVal)
    {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) :
    (FoamCat.Reduced.homComplex K L).H ≃ₗ[k]
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).H :=
  (matchingRetractHEquiv P hT e f).trans (arcBendHomology P hT a b)

/-- `transferThenBendHEquiv` identifies every `(h, q)` cohomology piece with quantum shift
`-|E|`. -/
theorem transferThenBend_grade (hT : Transcendental k P.teeVal)
    {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) (h q : ℤ) :
    ((FoamCat.Reduced.homComplex K L).Hdeg h q).map
        (transferThenBendHEquiv P hT e f).toLinearMap =
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card E) := by
  change ((FoamCat.Reduced.homComplex K L).Hdeg h q).map
    ((arcBendHomology P hT a b).toLinearMap.comp
      (MatchingModel.homDeformationRetract hT e f).project.mapH) = _
  rw [Submodule.map_comp, deformationRetract_mapH_Hdeg]
  exact arcBendHomology_grade P hT a b h q

end ReducedAndHomologyBend

/-! ### 4.3 Arc disk bend and functorial link-homology comparison (`ArcBend`) -/

section ArcDiskAndFunctorialBend

universe u v w
variable {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
  (P : Pigments R) (hT : Transcendental k P.teeVal)

/-- The quantum shift `arcRoundShift a b = -m` equals `-|Matching.Evens m|`. -/
theorem arcRoundShift_eq_neg_card {m : ℕ} (a b : Matching m) :
    Gl2DiskTheory.arcRoundShift a b = -(Fintype.card (Matching.Evens m) : ℤ) := by
  rw [Gl2DiskTheory.arcRoundShift, Matching.card_evens a]

/-- Explicit `k`-linear equivalence on every `(h, q)` bidegree induced by
`Gl2DiskTheory.arcBendToDiagram`. -/
def arcBendToDiagramHdegEquiv {m : ℕ} (a b : Matching m) (D : Diagram P k Empty)
    (hD : D = Gl2DiskTheory.arcRoundedDiagram P a b) (h q : ℤ) :
    (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
      ((Gl2DiskTheory.arc P hT).web b)).Hdeg h q ≃ₗ[k]
        D.linkComplex.Hdeg h (q + Gl2DiskTheory.arcRoundShift a b) :=
  (LinearEquiv.submoduleMap (Gl2DiskTheory.arcBendToDiagram P hT a b D hD) _).trans
    (LinearEquiv.ofEq _ _ (Gl2DiskTheory.arcBendToDiagram_grade P hT a b D hD h q))

include hT in
/-- The `(0, q)` cohomology of the arc rounded diagram has exact rank
`arcRank m (a.circleCount b) (q + m)`. -/
theorem arcRoundedDiagram_Hdeg_zero_finrank {m : ℕ} (a b : Matching m) (q : ℤ) :
    Module.finrank k ((Gl2DiskTheory.arcRoundedDiagram (k := k) P a b).linkComplex.Hdeg 0 q) =
      arcRank m (a.circleCount b) (q + m) := by
  change Module.finrank k
    ((Diagram.linkComplex (.flat (roundedObj P (Gl2DiskTheory.arcGenerator (k := k) P a)
      (Gl2DiskTheory.arcGenerator (k := k) P b) 0))).Hdeg 0 q) = _
  rw [roundedLinkComplex_Hdeg_zero_finrank P hT, Matching.card_evens a]
  exact Matching.finrank_homDeg_toArc a b P k hT (Classical.choice ⟨a⟩) (q + m)

include hT in
/-- The cohomology of the arc rounded diagram vanishes off homological degree `0`. -/
theorem arcRoundedDiagram_Hdeg_ne_zero {m : ℕ} (a b : Matching m)
    {h : ℤ} (hh : h ≠ 0) (q : ℤ) :
    (Gl2DiskTheory.arcRoundedDiagram (k := k) P a b).linkComplex.Hdeg h q = ⊥ :=
  roundedLinkComplex_Hdeg_ne_zero P hT _ _ hh q

/-- Explicit `k`-linear equivalence on every `(h, q)` bidegree for `FunctorialGl2Theory.ofArcBend`.
-/
def ofArcBendHdegEquiv
    {Label : Type} (templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label)
    (closedBoundary : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k closedBoundary)
    (spherical : SphericalMovieGeometry templates closedBoundary realizesLink)
    (signedMovies : SignedSphericalMovies spherical)
    {m : ℕ} (a b : Matching m) (ℓ : FramedLink)
    (hD : (spherical.diagram ℓ).diagram = Gl2DiskTheory.arcRoundedDiagram P a b) (h q : ℤ) :
    let T := FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink
      spherical signedMovies
    ((T.disk m).Hom (T.web a) (T.web b)).Hdeg h q ≃ₗ[k]
      (T.linkComplex ℓ).Hdeg h (q + Gl2DiskTheory.arcRoundShift a b) :=
  (LinearEquiv.submoduleMap
    (FunctorialGl2Theory.ofArcBend P hT templates closedBoundary realizesLink
      spherical signedMovies a b ℓ hD) _).trans
    (LinearEquiv.ofEq _ _
      (FunctorialGl2Theory.ofArcBend_grade P hT templates closedBoundary realizesLink
        spherical signedMovies a b ℓ hD h q))

/-- Whenever a framed link `ℓ` is realized by `arcRoundedDiagram P a b`, its `(0, q)` link
homology in `FunctorialGl2Theory.ofArc` has exact rank `arcRank m (a.circleCount b) (q + m)`
and vanishes for `h ≠ 0`. -/
theorem ofArcBend_finrank_and_vanishing
    {Label : Type} (templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label)
    (closedBoundary : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k closedBoundary)
    (spherical : SphericalMovieGeometry templates closedBoundary realizesLink)
    (signedMovies : SignedSphericalMovies spherical)
    {m : ℕ} (a b : Matching m) (ℓ : FramedLink)
    (hD : (spherical.diagram ℓ).diagram = Gl2DiskTheory.arcRoundedDiagram P a b) (q : ℤ) :
    let T := FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink
      spherical signedMovies
    Module.finrank k ((T.linkComplex ℓ).Hdeg 0 q) = arcRank m (a.circleCount b) (q + m) ∧
      (∀ {h : ℤ}, h ≠ 0 → (T.linkComplex ℓ).Hdeg h q = ⊥) := by
  intro T
  have hcmplx : T.linkComplex ℓ =
      (Gl2DiskTheory.arcRoundedDiagram (k := k) P a b).linkComplex := by
    change (spherical.diagram ℓ).diagram.linkComplex = _
    rw [hD]
  rw [hcmplx]
  exact ⟨arcRoundedDiagram_Hdeg_zero_finrank P hT a b q,
    fun hh => arcRoundedDiagram_Hdeg_ne_zero P hT a b hh q⟩

/-- Direct bridge from reduced matching foam Hom homology on `arcGenerator` to
`(FunctorialGl2Theory.ofArc ...).linkHomology ℓ` (uniting `MatchingDG` and `ArcBend`). -/
def matchingFoamToOfArcLinkHomology
    {Label : Type} (templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label)
    (closedBoundary : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k closedBoundary)
    (spherical : SphericalMovieGeometry templates closedBoundary realizesLink)
    (signedMovies : SignedSphericalMovies spherical)
    {m : ℕ} (a b : Matching m) (ℓ : FramedLink)
    (hD : (spherical.diagram ℓ).diagram = Gl2DiskTheory.arcRoundedDiagram P a b) :
    (FoamCat.Reduced.homComplex
      (matchingCx P (Gl2DiskTheory.arcGenerator (k := k) P a))
      (matchingCx P (Gl2DiskTheory.arcGenerator (k := k) P b))).H ≃ₗ[k]
        (FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink
          spherical signedMovies).linkHomology ℓ :=
  (homMapHEquiv P hT (Gl2DiskTheory.arcGenerator (k := k) P a)
    (Gl2DiskTheory.arcGenerator (k := k) P b)).trans
    (FunctorialGl2Theory.ofArcBend P hT templates closedBoundary realizesLink
      spherical signedMovies a b ℓ hD)

/-- `matchingFoamToOfArcLinkHomology` preserves every `(h, q)` bidegree with exact shift `-m`. -/
theorem matchingFoamToOfArcLinkHomology_grade
    {Label : Type} (templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label)
    (closedBoundary : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k closedBoundary)
    (spherical : SphericalMovieGeometry templates closedBoundary realizesLink)
    (signedMovies : SignedSphericalMovies spherical)
    {m : ℕ} (a b : Matching m) (ℓ : FramedLink)
    (hD : (spherical.diagram ℓ).diagram = Gl2DiskTheory.arcRoundedDiagram P a b) (h q : ℤ) :
    ((FoamCat.Reduced.homComplex
      (matchingCx P (Gl2DiskTheory.arcGenerator (k := k) P a))
      (matchingCx P (Gl2DiskTheory.arcGenerator (k := k) P b))).Hdeg h q).map
        (matchingFoamToOfArcLinkHomology P hT templates closedBoundary realizesLink
          spherical signedMovies a b ℓ hD).toLinearMap =
      ((FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink
        spherical signedMovies).linkComplex ℓ).Hdeg h (q - m) := by
  change ((FoamCat.Reduced.homComplex
    (matchingCx P (Gl2DiskTheory.arcGenerator (k := k) P a))
    (matchingCx P (Gl2DiskTheory.arcGenerator (k := k) P b))).Hdeg h q).map
      ((FunctorialGl2Theory.ofArcBend P hT templates closedBoundary realizesLink
        spherical signedMovies a b ℓ hD).toLinearMap.comp
        (homMap P hT (Gl2DiskTheory.arcGenerator (k := k) P a)
          (Gl2DiskTheory.arcGenerator (k := k) P b)).mapH) = _
  rw [Submodule.map_comp, homMap_mapH_Hdeg]
  have hg := FunctorialGl2Theory.ofArcBend_grade P hT templates closedBoundary realizesLink
    spherical signedMovies a b ℓ hD h q
  change ((Arc₀.homComplex hT (Gl2DiskTheory.arcGenerator (k := k) P a)
    (Gl2DiskTheory.arcGenerator (k := k) P b)).Hdeg h q).map
      (FunctorialGl2Theory.ofArcBend P hT templates closedBoundary realizesLink
        spherical signedMovies a b ℓ hD).toLinearMap =
      ((FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink
        spherical signedMovies).linkComplex ℓ).Hdeg h (q + Gl2DiskTheory.arcRoundShift a b) at hg
  simpa only [Gl2DiskTheory.arcRoundShift, sub_eq_add_neg] using hg

end ArcDiskAndFunctorialBend

/-! ### 4.4 Bundled Package 4: Matching Bend, Reduced Bend, Bend Homology & Arc Bend -/

/-- Bundled package uniting `MatchingBend`, `ReducedBend`, `MatchingBendHomology`, and `ArcBend`:
integral-to-Lee bend coherence, Lee-bend homotopy detection, reduced rounded state-space
equivalences and binomial ranks, bigraded bend homology equivalences, transfer-then-bend
cohomology, and noncrossing arc-disk bends (Paper F Lemma 2.2, l.1201–1211, 1229–1231,
1295–1303, 1346–1354). -/
structure MatchingReducedArcBendPackage
    (E : Type) [Fintype E] [DecidableEq E]
    (R S k : Type) [CommRing R] [CommRing S] [Field k]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S)) where
  /-- Integral `bendFoam` specializes entrywise to the unfiltered Lee `bendEntry`. -/
  bend_specialization_coherence : ∀ (a b : Arc P k E) (n m : ℤ) (f : obj P a n ⟶ obj P b m),
    (bendFoam P a b (m - n) f).val.map φ =
      (bendEntry φ a b n m ((FoamCat.readSpecialization P φ).map f)).val
  /-- Equality of Lee bends detects both equivariant and reduced `T = 0` chain homotopy. -/
  lee_bend_homotopy_detection :
    ∀ {D D' : Diagram P k E} {a b : Arc P k E} {n m : ℤ}
      (left : BraidReduction D (.flat (obj P a n)))
      (right : BraidReduction D' (.flat (obj P b m)))
      (f g : D.complex ⟶ D'.complex),
      matchingBend φ left right
          (Cx.chainClass₀ ((Cx.map (FoamCat.readSpecialization P φ)).map f)) =
        matchingBend φ left right
          (Cx.chainClass₀ ((Cx.map (FoamCat.readSpecialization P φ)).map g)) →
      Cx.Homotopic f g ∧
        Cx.Homotopic ((Cx.map (FoamCat₀.reduce P k E)).map f)
          ((Cx.map (FoamCat₀.reduce P k E)).map g)
  /-- Reduced matching Homs are linearly equivalent to reduced rounded states with shift `-|E|`. -/
  reducedBendEquiv : ∀ (a b : Arc P k E) (n m : ℤ),
    ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) ≃ₗ[k]
      ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
        (FoamCat₀.reduce P k Empty).obj (roundedObj P a b ((m - n) - Fintype.card E)))
  /-- Exact `k`-rank of reduced closed rounded state spaces and rank `1` at minimal degree. -/
  closed_reduced_ranks :
    (∀ (a b : Arc P k E) (q : ℤ),
      Module.finrank k
          ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
            (FoamCat₀.reduce P k Empty).obj (roundedObj P a b q)) =
        Module.finrank k (Arc₀.homDeg hT a b (q + Fintype.card E))) ∧
    (∀ (a b : Arc P k E),
      Module.finrank k
          ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
            (FoamCat₀.reduce P k Empty).obj (roundedObj P a b (-(Arc₀.circles a b : ℤ)))) = 1)
  /-- Bigraded bend homology triangle coherence and exact shift `-|E|`. -/
  bend_homology_coherence :
    (∀ (a b : Arc P k E) (ξ : (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).H),
      arcBendHomology P hT a b ((homMap P hT a b).mapH ξ) = matchingBendHomology P a b ξ) ∧
    (∀ (a b : Arc P k E) (h q : ℤ),
      Nonempty ((Arc₀.homComplex hT a b).Hdeg h q ≃ₗ[k]
        (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card E)))
  /-- Transfer-then-bend homology equivalence for arbitrary foam complexes with matching
  reductions. -/
  transfer_then_bend :
    ∀ {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
      (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) (h q : ℤ),
      ((FoamCat.Reduced.homComplex K L).Hdeg h q).map
          (transferThenBendHEquiv P hT e f).toLinearMap =
        (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card E)
  /-- Noncrossing arc-disk bend yields exact `arcRank m (a.circleCount b) (q + m)` and vanishes
  off `h = 0`. -/
  arc_disk_bend_ranks :
    ∀ {m : ℕ} (a b : Matching m) (q : ℤ),
      Module.finrank k ((Gl2DiskTheory.arcRoundedDiagram (k := k) P a b).linkComplex.Hdeg 0 q) =
        arcRank m (a.circleCount b) (q + m) ∧
      (∀ {h : ℤ}, h ≠ 0 →
        (Gl2DiskTheory.arcRoundedDiagram (k := k) P a b).linkComplex.Hdeg h q = ⊥)

/-- Constructive builder for `MatchingReducedArcBendPackage`. -/
def MatchingReducedArcBendPackage.build
    {E : Type} [Fintype E] [DecidableEq E]
    {R S k : Type} [CommRing R] [CommRing S] [Field k]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S)) :
    MatchingReducedArcBendPackage E R S k P φ hT hLee hScalar where
  bend_specialization_coherence := fun a b n m f => bendFoam_specialize_eq_bendEntry φ a b n m f
  lee_bend_homotopy_detection := fun left right f g hb =>
    homotopic_of_matchingBend_eq φ hT hLee hScalar left right f g hb
  reducedBendEquiv := fun a b n m => reducedBendHomEquiv P a b n m
  closed_reduced_ranks :=
    ⟨fun a b q => closedReducedHom_finrank P hT a b q,
     fun a b => closedReducedHom_finrank_min P hT a b⟩
  bend_homology_coherence :=
    ⟨fun a b ξ => arcBendHomology_comp_homMap P hT a b ξ,
     fun a b h q => ⟨arcBendHdegEquiv P hT a b h q⟩⟩
  transfer_then_bend := fun e f h q => transferThenBend_grade P hT e f h q
  arc_disk_bend_ranks := fun a b q =>
    ⟨arcRoundedDiagram_Hdeg_zero_finrank P hT a b q,
     fun hh => arcRoundedDiagram_Hdeg_ne_zero P hT a b hh q⟩

end MatchingReducedArcBend

/-! ## Section 5: Master Matching–Lee–Bend Unifying Assembly -/

section MasterAssembly

/-! ### 5.1 Cross-package coherence theorems uniting all 15 leaves -/

/-- **Cross-package Coherence 1 — Full Lattice–Arc–Bend Diamond**:
For any matching arcs `a, b` and shifts `n, m`, routing a homogeneous matching foam through
`arcFoamEquiv.symm → reducedArcDegreeEquiv → reducedHomEquiv.symm → reducedBendHomEquiv` gives the
exact same reduced rounded state as routing directly through `FoamCat₀.reduce → reducedBendHomEquiv`
(bridging `MatchingLattice`, `MatchingGenerators`, `MatchingSpanning`, `MatchingFibre`,
`MatchingDecoder`, and `ReducedBend`). -/
theorem lattice_arc_bend_diamond
    {E R k : Type} [Fintype E] [DecidableEq E] [CommRing R] [CommRing k]
    [Algebra k R] [Invertible (2 : R)]
    (P : Pigments R) (hT : Transcendental k P.teeVal)
    (a b : Arc P k E) (n m : ℤ) (f : obj P a n ⟶ obj P b m) :
    arcHomDegEquivClosedReduced P hT a b n m
        (reducedArcDegreeEquiv P hT a b (m - n)
          (Submodule.Quotient.mk ((arcFoamEquiv P a b (m - n)).symm f))) =
      closedReductionMap P a b (m - n) (bendFoam P a b (m - n) f) := by
  have h1 : (reducedHomEquiv P hT a b n m).symm
      (reducedArcDegreeEquiv P hT a b (m - n)
        (Submodule.Quotient.mk ((arcFoamEquiv P a b (m - n)).symm f))) =
      (FoamCat₀.reduce P k E).map f := by
    apply (reducedHomEquiv P hT a b n m).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [reducedArcDegreeEquiv_mk]
    obtain ⟨g, rfl⟩ := arcToFoam_surjective P a b (m - n) f
    have hinv : (arcFoamEquiv P a b (m - n)).symm (arcToFoam P a b (m - n) g) = g :=
      (arcFoamEquiv P a b (m - n)).symm_apply_apply g
    rw [hinv]
    exact (reducedHomEquiv_reduce P hT a b n m g).symm
  change reducedBendHomEquiv P a b n m ((reducedHomEquiv P hT a b n m).symm _) = _
  rw [h1]
  exact reducedBendHomEquiv_reduce P a b n m f

/-- **Cross-package Coherence 2 — DG–Transfer–Bend–Lee Master Pipeline**:
Given diagrams `D, E` with braid reductions onto flat single-matching complexes `matchingCx P a`
and `matchingCx P b`, all five perspectives lock together:
(1) `FoamCat.Reduced.homComplex D.complex E.complex` deformation-retracts onto `Arc₀.homComplex`;
(2) its cohomology identifies via `transferThenBendHEquiv` with `(Diagram.linkComplex
(.flat (roundedObj P a b 0))).H` shifting quantum degree by `-|O|`;
(3) its `(0, q)` cohomology has exact `k`-rank `Module.finrank k (Arc₀.homDeg hT a b q)` and
vanishes for `h ≠ 0`;
(4) its unfiltered Lee Hom homology identifies via `matchingBendEquiv` with the closed vacuum Lee
homology;
(5) equality of Lee bends for equivariant maps `f, g : D.complex ⟶ E.complex` implies chain
homotopy both over the polynomial parameter and at `T = 0`. -/
theorem dg_transfer_bend_lee_pipeline
    {O R S k : Type} [Fintype O] [DecidableEq O] [CommRing R] [CommRing S] [CommRing k]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S))
    {D E : Diagram P k O} {a b : Arc P k O}
    (left : BraidReduction D (.flat (obj P a 0)))
    (right : BraidReduction E (.flat (obj P b 0))) :
    Nonempty (GComplex.DeformationRetract
      (FoamCat.Reduced.homComplex D.complex E.complex) (Arc₀.homComplex hT a b)) ∧
    (∀ h q : ℤ,
      ((FoamCat.Reduced.homComplex D.complex E.complex).Hdeg h q).map
          (transferThenBendHEquiv P hT left.equiv right.equiv).toLinearMap =
        (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card O)) ∧
    (∀ q : ℤ,
      Module.finrank k ((FoamCat.Reduced.homComplex D.complex E.complex).Hdeg 0 q) =
        Module.finrank k (Arc₀.homDeg hT a b q)) ∧
    (∀ {h : ℤ}, h ≠ 0 → ∀ q : ℤ,
      (FoamCat.Reduced.homComplex D.complex E.complex).Hdeg h q = ⊥) ∧
    Nonempty ((Cx.homComplex₀ (k := k)
        ((Cx.map (FoamCat.readSpecialization P φ)).obj D.complex)
        ((Cx.map (FoamCat.readSpecialization P φ)).obj E.complex)).H ≃ₗ[k]
      (SignedSphericalMovies.leeVacuumHom φ (.flat (roundedMatching a b))).H) ∧
    (∀ (f g : D.complex ⟶ E.complex),
      matchingBend φ left right
          (Cx.chainClass₀ ((Cx.map (FoamCat.readSpecialization P φ)).map f)) =
        matchingBend φ left right
          (Cx.chainClass₀ ((Cx.map (FoamCat.readSpecialization P φ)).map g)) →
      Cx.Homotopic f g ∧
        Cx.Homotopic ((Cx.map (FoamCat₀.reduce P k O)).map f)
          ((Cx.map (FoamCat₀.reduce P k O)).map g)) :=
  ⟨⟨MatchingModel.homDeformationRetract hT left.equiv right.equiv⟩,
   fun h q => transferThenBend_grade P hT left.equiv right.equiv h q,
   fun q => matchingRetract_Hdeg_zero_finrank P hT left.equiv right.equiv q,
   fun hh q => matchingRetract_Hdeg_ne_zero P hT left.equiv right.equiv hh q,
   ⟨matchingBendEquiv φ left right⟩,
   fun f g hb => homotopic_of_matchingBend_eq φ hT hLee hScalar left right f g hb⟩

/-- **Cross-package Coherence 3 — Split-Closure Lee–Rank–Bend Coherence**:
On a disjoint union of matching arcs `sumArc P a c` and `sumArc P b d`, circle counts add,
undotted degrees add, the bend shift `-|E ⊕ F|` equals `-|E| + (-|F|)`, specialized Lee state
ranks multiply (`2^(c₁ + c₂) = 2^c₁ * 2^c₂`), and the minimal closed rounded state space has
rank `1` at `-(c₁ + c₂)` (uniting `MatchingSplit`, `LeeStates`, `MatchingFibre`, `ReducedBend`,
and `MatchingBendHomology`). -/
theorem split_lee_rank_bend_coherence
    {E F R S k : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [CommRing R] [CommRing S] [CommRing k] [Nontrivial k]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S))
    (a b : Arc P k E) (c d : Arc P k F) :
    Arc₀.circles (sumArc P a c) (sumArc P b d) = Arc₀.circles a b + Arc₀.circles c d ∧
    undottedDegree ((sumArc P b d).perm⁻¹ * (sumArc P a c).perm) =
      undottedDegree (b.perm⁻¹ * a.perm) + undottedDegree (d.perm⁻¹ * c.perm) ∧
    (-(Fintype.card (E ⊕ F) : ℤ)) = -(Fintype.card E : ℤ) + -(Fintype.card F : ℤ) ∧
    Module.finrank k
        ((P.map φ.toRingHom).homSub k ((sumArc P b d).perm⁻¹ * (sumArc P a c).perm)) =
      2 ^ Arc₀.circles a b * 2 ^ Arc₀.circles c d ∧
    Module.finrank k
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
          (FoamCat₀.reduce P k Empty).obj
            (roundedObj P (sumArc P a c) (sumArc P b d)
              (-((Arc₀.circles a b + Arc₀.circles c d : ℕ) : ℤ)))) = 1 := by
  refine ⟨circles_sumArc P a b c d, undottedDegree_sumArc P a b c d, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Nat.cast_add]
    omega
  · rw [sumArc_relativePerm,
      leeSplit_finrank (P.map φ.toRingHom) (by rw [P.map_teeVal φ, hLee]) hScalar,
      leeBasis_finrank (P.map φ.toRingHom) (by rw [P.map_teeVal φ, hLee]) hScalar,
      leeBasis_finrank (P.map φ.toRingHom) (by rw [P.map_teeVal φ, hLee]) hScalar,
      TauCeti.orbitCount_def, TauCeti.orbitCount_def,
      Arc₀.circles_eq_natCard, Arc₀.circles_eq_natCard]
  · rw [← circles_sumArc P a b c d]
    exact closedReducedHom_finrank_min P hT (sumArc P a c) (sumArc P b d)

/-- **Cross-package Coherence 4 — Noncrossing Disk–Foam–Link Master Bridge**:
For any `m : ℕ`, reference matching `r`, matchings `a, b : Matching m`, and framed link `ℓ`
realizing `arcRoundedDiagram P a b`, the noncrossing normal form, noncrossing dg & category
equivalences, `arcRank` formula, and `FunctorialGl2Theory.ofArcBend` link-homology identification
hold simultaneously (uniting `MatchingLattice`, `MatchingSpanning`, `MatchingFibre`, `MatchingDG`,
`MatchingBendHomology`, and `ArcBend`). -/
theorem noncrossing_disk_foam_link_bridge
    {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
    (P : Pigments R) (hT : Transcendental k P.teeVal)
    {Label : Type} (templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label)
    (closedBoundary : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k closedBoundary)
    (spherical : SphericalMovieGeometry templates closedBoundary realizesLink)
    (signedMovies : SignedSphericalMovies spherical)
    {m : ℕ} (r a b : Matching m) (ℓ : FramedLink)
    (hD : (spherical.diagram ℓ).diagram = Gl2DiskTheory.arcRoundedDiagram P a b) :
    let T := FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink
      spherical signedMovies
    MatchingNormalForm (k := k) P r ∧
    (noncrossingDGComparison P hT r).IsQuasiFullyFaithful ∧
    Nonempty (totalMatchingOn P (Matching.toArc P k r) ≌ arcOn P (Matching.toArc P k r)) ∧
    (∀ q : ℤ,
      Module.finrank k ((T.linkComplex ℓ).Hdeg 0 q) = arcRank m (a.circleCount b) (q + m)) ∧
    (∀ h q : ℤ,
      ((FoamCat.Reduced.homComplex
        (matchingCx P (Gl2DiskTheory.arcGenerator (k := k) P a))
        (matchingCx P (Gl2DiskTheory.arcGenerator (k := k) P b))).Hdeg h q).map
          (matchingFoamToOfArcLinkHomology P hT templates closedBoundary realizesLink
            spherical signedMovies a b ℓ hD).toLinearMap =
        (T.linkComplex ℓ).Hdeg h (q - m)) :=
  ⟨matchingNormalForm P r,
   noncrossingDGComparison_quasiFullyFaithful P hT r,
   ⟨noncrossingEquivalence P hT r⟩,
   fun q => (ofArcBend_finrank_and_vanishing P hT templates closedBoundary realizesLink
     spherical signedMovies a b ℓ hD q).1,
   fun h q => matchingFoamToOfArcLinkHomology_grade P hT templates closedBoundary realizesLink
     spherical signedMovies a b ℓ hD h q⟩

/-! ### 5.2 Top-Level Master Package, Builder, and Existence Theorem -/

/-- Top-level unifying master assembly package combining all four packages
(`MatchingLatticeFibreDecoderPackage`, `MatchingSingleDGTransferPackage`,
`LeeStatesSplittingPackage`, and `MatchingReducedArcBendPackage`) together with cross-package
coherence theorems bridging all fifteen pure matching, Lee, and bend leaves
(Paper F, Sections 2.2–2.4, l.1191–1232, 1272–1283, 1294–1306, 1334–1354, 1383). -/
structure MatchingLeeBendAssemblyPackage
    (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (R S k : Type) [CommRing R] [CommRing S] [Field k]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S)) where
  /-- Package 1: matching lattice, generators, spanning, fibre, and normalized decoder. -/
  latticeFibreDecoder : MatchingLatticeFibreDecoderPackage E R k P hT
  /-- Package 2: single-matching complexes, dg comparison, linearity, and derived-end transfer. -/
  singleDGTransfer : MatchingSingleDGTransferPackage E R k P hT
  /-- Package 3: Lee specialization, homotopy detection, split closures, and Künneth naturality. -/
  leeStatesSplitting : LeeStatesSplittingPackage E F R S k P φ hT hLee hScalar
  /-- Package 4: matching bend, reduced bend, graded bend homology, and arc-disk bends. -/
  reducedArcBend : MatchingReducedArcBendPackage E R S k P φ hT hLee hScalar
  /-- Cross-package diamond: lattice–arc–bend coherence on every homogeneous matching foam. -/
  diamond_coherence : ∀ (a b : Arc P k E) (n m : ℤ) (f : obj P a n ⟶ obj P b m),
    arcHomDegEquivClosedReduced P hT a b n m
        (reducedArcDegreeEquiv P hT a b (m - n)
          (Submodule.Quotient.mk ((arcFoamEquiv P a b (m - n)).symm f))) =
      closedReductionMap P a b (m - n) (bendFoam P a b (m - n) f)
  /-- Cross-package split coherence: circles, undotted degrees, bend shift, Lee ranks, and
  minimal closed rounded state space on every split closure. -/
  split_coherence : ∀ (a b : Arc P k E) (c d : Arc P k F),
    Arc₀.circles (sumArc P a c) (sumArc P b d) = Arc₀.circles a b + Arc₀.circles c d ∧
    undottedDegree ((sumArc P b d).perm⁻¹ * (sumArc P a c).perm) =
      undottedDegree (b.perm⁻¹ * a.perm) + undottedDegree (d.perm⁻¹ * c.perm) ∧
    (-(Fintype.card (E ⊕ F) : ℤ)) = -(Fintype.card E : ℤ) + -(Fintype.card F : ℤ) ∧
    Module.finrank k
        ((P.map φ.toRingHom).homSub k ((sumArc P b d).perm⁻¹ * (sumArc P a c).perm)) =
      2 ^ Arc₀.circles a b * 2 ^ Arc₀.circles c d ∧
    Module.finrank k
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
          (FoamCat₀.reduce P k Empty).obj
            (roundedObj P (sumArc P a c) (sumArc P b d)
              (-((Arc₀.circles a b + Arc₀.circles c d : ℕ) : ℤ)))) = 1
  /-- Cross-package pipeline: DG–transfer–bend–Lee coherence for every pair of diagrams reducing
  to flat matching generators. -/
  pipeline_coherence :
    ∀ {D D' : Diagram P k E} {a b : Arc P k E}
      (left : BraidReduction D (.flat (obj P a 0)))
      (right : BraidReduction D' (.flat (obj P b 0))),
      Nonempty (GComplex.DeformationRetract
        (FoamCat.Reduced.homComplex D.complex D'.complex) (Arc₀.homComplex hT a b)) ∧
      (∀ h q : ℤ,
        ((FoamCat.Reduced.homComplex D.complex D'.complex).Hdeg h q).map
            (transferThenBendHEquiv P hT left.equiv right.equiv).toLinearMap =
          (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card E)) ∧
      (∀ q : ℤ,
        Module.finrank k ((FoamCat.Reduced.homComplex D.complex D'.complex).Hdeg 0 q) =
          Module.finrank k (Arc₀.homDeg hT a b q)) ∧
      (∀ {h : ℤ}, h ≠ 0 → ∀ q : ℤ,
        (FoamCat.Reduced.homComplex D.complex D'.complex).Hdeg h q = ⊥) ∧
      Nonempty ((Cx.homComplex₀ (k := k)
          ((Cx.map (FoamCat.readSpecialization P φ)).obj D.complex)
          ((Cx.map (FoamCat.readSpecialization P φ)).obj D'.complex)).H ≃ₗ[k]
        (SignedSphericalMovies.leeVacuumHom φ (.flat (roundedMatching a b))).H) ∧
      (∀ (f g : D.complex ⟶ D'.complex),
        matchingBend φ left right
            (Cx.chainClass₀ ((Cx.map (FoamCat.readSpecialization P φ)).map f)) =
          matchingBend φ left right
            (Cx.chainClass₀ ((Cx.map (FoamCat.readSpecialization P φ)).map g)) →
        Cx.Homotopic f g ∧
          Cx.Homotopic ((Cx.map (FoamCat₀.reduce P k E)).map f)
            ((Cx.map (FoamCat₀.reduce P k E)).map g))

/-- Constructive master assembly builder across all fifteen matching, Lee, and bend leaves. -/
def matchingLeeBendAssemblyMaster
    (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (R S k : Type) [CommRing R] [CommRing S] [Field k]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S)) :
    MatchingLeeBendAssemblyPackage E F R S k P φ hT hLee hScalar where
  latticeFibreDecoder := MatchingLatticeFibreDecoderPackage.build (E := E) P hT
  singleDGTransfer := MatchingSingleDGTransferPackage.build (E := E) P hT
  leeStatesSplitting := LeeStatesSplittingPackage.build (E := E) (F := F) P φ hT hLee hScalar
  reducedArcBend := MatchingReducedArcBendPackage.build (E := E) P φ hT hLee hScalar
  diamond_coherence := fun a b n m f => lattice_arc_bend_diamond P hT a b n m f
  split_coherence := fun a b c d => split_lee_rank_bend_coherence P φ hT hLee hScalar a b c d
  pipeline_coherence := fun left right =>
    dg_transfer_bend_lee_pipeline P φ hT hLee hScalar left right

/-- Existence theorem for the unified matching–Lee–bend assembly package across all fifteen pure
`ExoticS4.Lib.Gl2.Tangle` matching, Lee, and bend leaves. -/
theorem matchingLeeBendAssembly_master
    (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (R S k : Type) [CommRing R] [CommRing S] [Field k]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    (P : Pigments R) (φ : R →ₐ[k] S)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k S)) :
    Nonempty (MatchingLeeBendAssemblyPackage E F R S k P φ hT hLee hScalar) :=
  ⟨matchingLeeBendAssemblyMaster E F R S k P φ hT hLee hScalar⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.MatchingLeeBendAssembly
