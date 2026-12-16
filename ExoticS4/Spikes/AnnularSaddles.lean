module

public import ExoticS4.Lib.Gl2.Tangle.MatchingFibre
public import ExoticS4.Lib.Annular.RelativeChains
public import ExoticS4.Lib.Homological.Hochschild.TensorCoordinates
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Matching foams in the annular cyclic word

For the four-foot test of X 3982–3996, 4454–4457, read actual reduced foam
Homs at their marked matching into the specialized arc category. Keeping the
two base objects gives both faces of the normalized bar. The geometric
annular Hom comparison of X 1752–1761 is a further construction.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.AnnularSaddles

open CategoryTheory Gl2 Gl2.Tangle Gl2.Tangle.MatchingModel Hochschild

variable {E R k : Type} [Fintype E] [DecidableEq E] [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] (P : Pigments R)

/-- Decode the generated foam matrix to its integral arc representative (F 1217–1232). -/
def decodeArc (a b : Arc P k E) (d : ℤ) :
    foamSub P k (web a.perm) (web b.perm) d →ₗ[k] (a ⟶ b) :=
  ((decode (k := k) P).comp (foamSub P k (web a.perm) (web b.perm) d).subtype).codRestrict _
    fun M => arcDegree_le_homSub P a b d (decode_mem_arcDegree P a b d M.property)

variable (hT : Transcendental k P.teeVal)

private theorem readFoam_rep {a b : Arc P k E} {i j : ℤ} (f : obj P a i ⟶ obj P b j) :
    (reducedHomEquiv P hT a b i j ((FoamCat₀.reduce P k E).map f)).val =
      (Arc₀.reduce P k E).map (decodeArc P a b (j - i) f) := by
  obtain ⟨v, rfl⟩ := arcToFoam_surjective P a b (j - i) f
  exact (reducedHomEquiv_reduce P hT a b i j v).trans
    (congrArg (Arc₀.reduce P k E).map (Subtype.ext (decode_encode (k := k) P v.val).symm))

private theorem decodeArc_comp {a b c : Arc P k E} {i j l : ℤ}
    (f : obj P a i ⟶ obj P b j) (g : obj P b j ⟶ obj P c l) :
    decodeArc P a c (l - i) (f ≫ g) =
      decodeArc P a b (j - i) f ≫ decodeArc P b c (l - j) g := by
  refine Subtype.ext (encode_injective (k := k) P ?_)
  rw [encode_comp]
  exact (encode_decode P (f ≫ g).property.supported).trans
    (congrArg₂ (· * ·) (encode_decode P f.property.supported)
      (encode_decode P g.property.supported)).symm

/-- Reading commutes with the product even when the two matchings differ
(X 3987–3996, 4454–4457). -/
theorem reducedHomEquiv_comp {a b c : Arc P k E} {i j l : ℤ}
    (f : (FoamCat₀.reduce P k E).obj (obj P a i) ⟶ (FoamCat₀.reduce P k E).obj (obj P b j))
    (g : (FoamCat₀.reduce P k E).obj (obj P b j) ⟶ (FoamCat₀.reduce P k E).obj (obj P c l)) :
    (reducedHomEquiv P hT a c i l (f ≫ g)).val =
      (reducedHomEquiv P hT a b i j f).val ≫ (reducedHomEquiv P hT b c j l g).val := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
  rw [← Functor.map_comp, readFoam_rep, readFoam_rep, readFoam_rep, decodeArc_comp,
    Functor.map_comp]

variable {m : ℕ} (r : Matching m)

/-- The actual shifted four-foot foam objects when `m = 2` (F 1203–1209). -/
abbrev diskObj (a : Matching m) (i : ℤ) :=
  (FoamCat₀.reduce P k (Matching.Evens m)).obj (obj P (Matching.toArc P k r a) i)

/-- A homogeneous reduced matching foam gives an actual cyclic letter, with its
two seam labels and quantum weight (X 3982–3993). -/
def letter {a b : Matching m} {i j : ℤ} (q : ℕ) (hq : j - i = q)
    (f : diskObj (k := k) P r a i ⟶ diskObj P r b j) :
    Arrow (Gl2.Annular.matchingDisk hT r) a b where
  weight := q
  val := (reducedHomEquiv P hT _ _ i j f).val
  homogeneous := by
    change _ ∈ (if (0 : ℤ) = 0 then Arc₀.homDeg hT _ _ q else ⊥)
    simp [← hq]

/-- Fusing two adjacent matching foams before or after reading the cut gives
the same homogeneous arrow (X 1752–1761, 3987–3996). -/
theorem letter_comp {a b c : Matching m} {i j l : ℤ} {p q : ℕ}
    (hp : j - i = p) (hq : l - j = q)
    (f : diskObj (k := k) P r a i ⟶ diskObj P r b j)
    (g : diskObj (k := k) P r b j ⟶ diskObj P r c l) :
    (letter P hT r p hp f).comp (letter P hT r q hq g) =
      letter P hT r (p + q) (by omega) (f ≫ g) := by
  exact Arrow.ext rfl (reducedHomEquiv_comp P hT f g).symm

/-- The adjacent four-foot matching (X 3987–3993, 4454–4457). -/
def adjacent : Matching 2 where
  σ := Equiv.swap 0 1 * Equiv.swap 2 3
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- The nested four-foot matching (X 3987–3993, 4454–4457). -/
def nested : Matching 2 where
  σ := Equiv.swap 0 3 * Equiv.swap 1 2
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- The two possible labels at the four-foot seam (X 4450–4456). -/
def side : Bool → Matching 2
  | false => adjacent
  | true => nested

/-- The adjacent and nested labels exhaust the noncrossing matchings at four feet
(X 3987–3996). -/
theorem side_surjective : Function.Surjective side := by
  intro a
  have partners (i j : Fin 4) (hi : a.σ 0 = i) (hj : a.σ i = 0) (hij : i ≠ j)
      (hj0 : j ≠ 0) : a.σ j ≠ 0 ∧ a.σ j ≠ i :=
    ⟨fun h => hij (a.σ.injective (hj.trans h.symm)),
      fun h => hj0 (a.σ.injective (h.trans hi.symm))⟩
  have hcases : a.σ 0 = 1 ∨ a.σ 0 = 3 := by
    generalize h : a.σ 0 = i
    fin_cases i
    · exact (a.noFix 0 h).elim
    · exact Or.inl rfl
    · have ha := (a.even_apply_iff 0).1 (h.symm ▸ (show Even ((2 : Fin 4).val) by decide))
      exact (ha (by decide)).elim
    · exact Or.inr rfl
  rcases hcases with h | h
  · have h1 : a.σ 1 = 0 := (congrArg a.σ h).symm.trans (a.invol 0)
    obtain ⟨h0, hone⟩ := partners 1 2 h h1 (by decide) (by decide)
    have h2 : a.σ 2 = 3 := by
      generalize hu : a.σ 2 = i
      fin_cases i
      · exact (h0 hu).elim
      · exact (hone hu).elim
      · exact (a.noFix 2 hu).elim
      · rfl
    have h3 : a.σ 3 = 2 := (congrArg a.σ h2).symm.trans (a.invol 2)
    refine ⟨false, ?_⟩
    suffices adjacent.σ = a.σ by cases adjacent; cases a; cases this; rfl
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  · have h3 : a.σ 3 = 0 := (congrArg a.σ h).symm.trans (a.invol 0)
    obtain ⟨h0, hthree⟩ := partners 3 1 h h3 (by decide) (by decide)
    have h1 : a.σ 1 = 2 := by
      generalize hu : a.σ 1 = i
      fin_cases i
      · exact (h0 hu).elim
      · exact (a.noFix 1 hu).elim
      · rfl
      · exact (hthree hu).elim
    have h2 : a.σ 2 = 1 := (congrArg a.σ h1).symm.trans (a.invol 1)
    refine ⟨true, ?_⟩
    suffices nested.σ = a.σ by cases nested; cases a; cases this; rfl
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm

/-- The even foot on the dotted arc (X 4454–4457). -/
abbrev p₀ : Matching.Evens 2 := ⟨0, by decide⟩

/-- The even foot on the other arc (X 4454–4457). -/
abbrev p₂ : Matching.Evens 2 := ⟨2, by decide⟩

/-- The fully cut web with the indicated matching (F 1229–1232). -/
abbrev cutWeb (s : Bool) := web ((side s).evenPerm adjacent)

/-- The elementary saddle exchanges the two actual web presentations (X 4454–4457). -/
theorem surgery_flip (s : Bool) : (cutWeb s).surgery p₀ p₂ = cutWeb (!s) := by
  cases s <;> exact Web.ext (Equiv.ext (by decide)) rfl

/-- Place a concrete generated four-foot foam in its homogeneous normalized
letter, using the quotient functor at the marked seam (X 3982–3996). -/
def place (s t : Bool) (q : ℕ) (M : foamSub P k (cutWeb s) (cutWeb t) q) :
    Arrow (Gl2.Annular.matchingDisk hT adjacent) (side s) (side t) :=
  letter P hT adjacent q (sub_zero (q : ℤ))
    ((FoamCat₀.reduce P k _).map
      (X := obj P (Matching.toArc P k adjacent (side s)) 0)
      (Y := obj P (Matching.toArc P k adjacent (side t)) q)
      ⟨M.val, M.property.of_eq (sub_zero (q : ℤ)).symm⟩)

/-- The actual degree-one saddle between the two four-foot matchings (X 4454–4457). -/
def flipFoam (s : Bool) : foamSub P k (cutWeb s) (cutWeb (!s)) 1 :=
  ⟨(cutWeb s).saddleMat P p₀ p₂, surgery_flip s ▸ IsFoam.saddle (cutWeb s) p₀ p₂ (by decide)⟩

/-- Dot the sheet at an even foot of the marked matching (X 3992–3996). -/
def dotFoam (s : Bool) (p : Matching.Evens 2) : foamSub P k (cutWeb s) (cutWeb s) 2 :=
  ⟨_, IsFoam.dot (cutWeb s) p⟩

private theorem place_val (s t : Bool) (q : ℕ) (M : foamSub P k (cutWeb s) (cutWeb t) q) :
    (place P hT s t q M).val = (Arc₀.reduce P k _).map
      (decodeArc P (Matching.toArc P k adjacent (side s))
        (Matching.toArc P k adjacent (side t)) q M) := by
  exact readFoam_rep P hT _

/-- On either matching the saddle and its reverse evaluate integrally to the
sum of the two sheet dots (X 3987–3996, 4454–4457). -/
theorem saddle_pair (s t : Bool) :
    (cutWeb s).saddleMat P p₀ p₂ * (cutWeb t).saddleMat P p₀ p₂ =
      (cutWeb s).dotMat P p₀ + (cutWeb s).dotMat P p₂ := by
  rw [← encode_saddle (k := R) P _ (show p₀ ≠ p₂ by decide),
    ← encode_saddle (k := R) P _ (show p₀ ≠ p₂ by decide), ← encode_product]
  rw [P.lam_mul_lam_swap_mul_theta_of_sameCycle _ (show p₀ ≠ p₂ by decide)
    (show (Equiv.swap p₀ p₂).SameCycle p₀ p₂ from ⟨1, by simp⟩),
    Equiv.swap_mul_self, mul_add, map_add, encode_dot P ((side s).evenPerm adjacent),
    encode_dot P ((side s).evenPerm adjacent)]

/-- Compose representatives in the generated matrix lattice (F 1196–1211). -/
def fuse {s t u : Bool} {p q : ℕ} (M : foamSub P k (cutWeb s) (cutWeb t) p)
    (N : foamSub P k (cutWeb t) (cutWeb u) q) :
    foamSub P k (cutWeb s) (cutWeb u) ((p + q : ℕ) : ℤ) :=
  ⟨M.val * N.val, (M.property.comp N.property).of_eq (Nat.cast_add p q).symm⟩

private theorem place_fuse {s t u : Bool} {p q : ℕ} (M : foamSub P k (cutWeb s) (cutWeb t) p)
    (N : foamSub P k (cutWeb t) (cutWeb u) q) :
    (place P hT s t p M).comp (place P hT t u q N) = place P hT s u (p + q) (fuse P M N) := by
  refine Arrow.ext rfl ?_
  change (place P hT s t p M).val ≫ (place P hT t u q N).val = _
  simp only [place_val, ← Functor.map_comp]
  exact congrArg (Arc₀.reduce P k _).map (decodeArc_comp P (i := 0) (j := p) (l := (p + q : ℕ))
    (a := Matching.toArc P k adjacent (side s)) (b := Matching.toArc P k adjacent (side t))
    (c := Matching.toArc P k adjacent (side u))
    ⟨M.val, M.property.of_eq (sub_zero _).symm⟩ ⟨N.val, N.property.of_eq (by
      change (q : ℤ) = (↑(p + q : ℕ) : ℤ) - p
      omega)⟩).symm

/-- In degree four the undotted cylinder multiplied by T is an actual
specialization relation, with its witness in degree zero (F 1196–1200). -/
theorem place_eq_of_parameter (s : Bool) (M N : foamSub P k (cutWeb s) (cutWeb s) 4)
    (h : M.val - N.val = P.teeVal • (cutWeb s).proj) :
    place P hT s s 4 M = place P hT s s 4 N := by
  unfold place
  congr 1
  exact (Quotient.functor_map_eq_iff _ _ _).2
    (mem_teeFoamSub.2 ⟨_, IsFoam.id (cutWeb s), h.symm⟩)

private theorem slide_dot (s t : Bool) :
    (cutWeb s).saddleMat P p₀ p₂ * (cutWeb t).dotMat P p₀ =
      (cutWeb s).dotMat P p₀ * (cutWeb s).saddleMat P p₀ p₂ := by
  rw [← encode_dot (k := R) P ((side t).evenPerm adjacent),
    encode_dot P ((side s).evenPerm adjacent)]
  exact (Matrix.commute_diagonal _ _).eq

/-- Undotted saddle as a positive letter based at its two matching ends (X 4450–4456). -/
def flipLetter (s : Bool) := place P hT s (!s) 1 (flipFoam P s)

/-- The reverse saddle carries the dot at foot zero on the nested side (X 4454–4457). -/
def dottedReverse := place P hT true false 3 (fuse P (dotFoam P true p₀) (flipFoam P true))

omit [Fintype E] [DecidableEq E] in
/-- Fusing the marked cap dot with the return band reads the dotted reverse
saddle in the reduced disk (F l.1196–1232). -/
theorem dottedReverse_val :
    (dottedReverse P hT).val =
      (Gl2.Annular.matchingDisk hT adjacent).compL nested nested adjacent
        (flipLetter P hT true).val (place P hT true true 2 (dotFoam P true p₀)).val :=
  (congrArg Arrow.val
    (place_fuse P hT (dotFoam P true p₀) (flipFoam P true))).symm

/-- One dot on each disk at the specified seam matching (X 3992–3996). -/
def topLetter (s : Bool) := place P hT s s 4 (fuse P (dotFoam P s p₀) (dotFoam P s p₂))

/-- The face at the adjacent matching is its doubly dotted foam (X 3987–3996). -/
theorem adjacent_face :
    (flipLetter P hT false).comp (dottedReverse P hT) = topLetter P hT false := by
  refine (place_fuse P hT (flipFoam P false)
    (fuse P (dotFoam P true p₀) (flipFoam P true))).trans ?_
  apply place_eq_of_parameter
  dsimp only [fuse, flipFoam, dotFoam]
  rw [← Matrix.mul_assoc, slide_dot, Matrix.mul_assoc, saddle_pair, Matrix.mul_add,
    Web.dotMat_mul_dotMat, add_sub_cancel_right]

/-- The rotated face at the nested matching is its own doubly dotted foam
(X 3987–3996, 4005–4006). -/
theorem nested_face :
    (dottedReverse P hT).comp (flipLetter P hT false) = topLetter P hT true := by
  refine (place_fuse P hT (fuse P (dotFoam P true p₀) (flipFoam P true))
    (flipFoam P false)).trans ?_
  apply place_eq_of_parameter
  simp only [fuse, dotFoam, flipFoam, Matrix.mul_assoc, saddle_pair, Matrix.mul_add,
    Web.dotMat_mul_dotMat, add_sub_cancel_right]

/-- The dotted reverse at the cyclic slot and the forward saddle in the bar.
The seam before the bar is at the adjacent matching (X 3982–3993). -/
def seamedWord : Word (Gl2.Annular.matchingDisk hT adjacent) :=
  ⟨adjacent, nested, dottedReverse P hT, .cons (flipLetter P hT false) (Nat.zero_lt_succ 0)
    (Path.nil (C := Gl2.Annular.matchingDisk hT adjacent) nested)⟩

/-- The doubly dotted length-zero chain with its seam label (X 4005–4006). -/
def markedTop (s : Bool) : (Gl2.Annular.normalizedComplex hT adjacent).V :=
  Unreduced.normalizedInsert _ (tensor _ ⟨side s, side s, topLetter P hT s,
    Path.nil (C := Gl2.Annular.matchingDisk hT adjacent) (side s)⟩)

/-- In the actual normalized cyclic complex both base objects survive. The
differential moves the seam to the nested matching on the positive face
(X 3982–3996, 4005–4006, 4454–4457). -/
theorem normalized_boundary :
    (Gl2.Annular.normalizedComplex hT adjacent).d
        (Unreduced.normalizedTensor _ (Unreduced.forget (seamedWord P hT))) =
      markedTop P hT true - markedTop P hT false := by
  change (Unreduced.relativeComplex _).d _ = _
  rw [Unreduced.relativeComplex_d_forget, boundary_tensor]
  let C := Gl2.Annular.matchingDisk hT adjacent
  refine (congrArg (fun w => Unreduced.normalizedInsert C ((relations C).mkQ w))
    (boundary_one (dottedReverse P hT) (flipLetter P hT false) (Nat.zero_lt_succ 0))).trans ?_
  simp only [map_sub, nested_face P hT, adjacent_face P hT]
  rfl

/-- The reverse saddle with its target written at the original matching
(X 3987–3996, 4454–4457). -/
def oppositeLetter : (s : Bool) →
    Arrow (Gl2.Annular.matchingDisk hT adjacent) (side (!s)) (side s)
  | false => flipLetter P hT true
  | true => flipLetter P hT false

/-- The product of opposite saddles at either matching is the sum of the two
singly dotted identities after reduction (X 3987–3996). -/
theorem flip_pair (s : Bool) :
    (flipLetter P hT s).comp (oppositeLetter P hT s) =
      place P hT s s 2 (dotFoam P s p₀ + dotFoam P s p₂) := by
  cases s
  · exact (place_fuse P hT (flipFoam P false) (flipFoam P true)).trans
      (congrArg (place P hT false false 2) (Subtype.ext (saddle_pair P false true)))
  · exact (place_fuse P hT (flipFoam P true) (flipFoam P false)).trans
      (congrArg (place P hT true true 2) (Subtype.ext (saddle_pair P true false)))

/-- The maximal-length word of weight two at the indicated marked matching (X 4001–4007). -/
def undottedPairWord (s : Bool) : Word (Gl2.Annular.matchingDisk hT adjacent) :=
  let C := Gl2.Annular.matchingDisk hT adjacent
  cyclic C (⟨0, C.id (side s), C.id_deg (side s)⟩ : Arrow C (side s) (side s))
    (.cons (flipLetter P hT s) (Nat.zero_lt_succ 0)
      (.cons (oppositeLetter P hT s) (by cases s <;> exact Nat.zero_lt_succ 0)
        (Path.nil (C := C) (side s))))

/-- The first internal faces of both weight-two maximal-length words are the
negative saddle products, with the matching identity still in the cyclic slot
(X 3992–4007). -/
theorem undottedPair_internal_face (s : Bool) :
    let C := Gl2.Annular.matchingDisk hT adjacent
    projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
        (boundary C (tensor C (undottedPairWord P hT s))) =
      -tensor C (cyclic C (⟨0, C.id (side s), C.id_deg (side s)⟩ : Arrow C (side s) (side s))
        (.cons (place P hT s s 2 (dotFoam P s p₀ + dotFoam P s p₂)) (Nat.zero_lt_succ 1)
          (Path.nil (C := C) (side s)))) := by
  let C := Gl2.Annular.matchingDisk hT adjacent
  simpa only [undottedPairWord, flip_pair] using
    (first_internal_face (⟨0, C.id (side s), C.id_deg (side s)⟩ : Arrow C (side s) (side s)) rfl
      (flipLetter P hT s) rfl (oppositeLetter P hT s) (by cases s <;> rfl)
      (Path.nil (C := C) (side s)))

omit [Fintype E] [DecidableEq E] [Invertible (2 : R)] [CommRing k] [Algebra k R] in
private theorem diagonal_cycle_injective (a : Arc P k (Matching.Evens 2)) :
    Function.Injective
      (Quotient.mk (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm))) := by
  intro x y h
  obtain ⟨n, hn⟩ := Quotient.exact h
  simpa only [inv_mul_cancel, one_zpow, Equiv.Perm.one_apply] using hn

omit [Fintype E] [DecidableEq E] in
private theorem place_dot (s : Bool) (p : Matching.Evens 2) :
    let a := Matching.toArc P k adjacent (side s)
    (place P hT s s 2 (dotFoam P s p)).val =
      Arc₀.dotted₀ hT a a {Quotient.mk _ p} := by
  classical
  dsimp only
  rw [place_val]
  change (Arc₀.reduce P k _).map _ = (Arc₀.reduce P k _).map _
  apply congrArg (Arc₀.reduce P k _).map
  apply Subtype.ext
  rw [P.homBasis_apply, pow_zero, one_mul, Pigments.dotted, Finset.prod_singleton]
  let a := Matching.toArc P k adjacent (side s)
  have hout : (Quotient.mk (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)) p).out = p :=
    diagonal_cycle_injective P a (Quotient.out_eq _)
  rw [hout]
  change decode (k := k) P ((cutWeb s).dotMat P p) = P.lam (a.perm⁻¹ * a.perm) * P.dot p
  rw [inv_mul_cancel, ← encode_dot (k := k) P ((side s).evenPerm adjacent), decode_encode]

omit [Fintype E] [DecidableEq E] in
open Classical in
/-- The two named dots exhaust the two circles of the diagonal disk closure.
The actual reduced foam is the full dotted basis vector (F l.1196–1232). -/
theorem topLetter_val (s : Bool) :
    let a := Matching.toArc P k adjacent (side s)
    (topLetter P hT s).val = Arc₀.dotted₀ hT a a Finset.univ := by
  classical
  let a := Matching.toArc P k adjacent (side s)
  let orbit := Quotient.mk (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm))
  have hinj := diagonal_cycle_injective P a
  have hd : orbit p₀ ≠ orbit p₂ := fun h => (show p₀ ≠ p₂ by decide) (hinj h)
  have ho (p : Matching.Evens 2) : (orbit p).out = p := hinj (Quotient.out_eq _)
  have he : (Finset.univ : Finset (_root_.Quotient
      (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))) = {orbit p₀, orbit p₂} := by
    symm
    apply Finset.eq_univ_iff_forall.2
    intro x
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    rcases p with ⟨i, hi⟩
    fin_cases i
    · exact Finset.mem_insert_self _ _
    · exact (show ¬ Even (1 : ℕ) by decide) hi |>.elim
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact (show ¬ Even (3 : ℕ) by decide) hi |>.elim
  dsimp only
  rw [topLetter, place_val]
  change (Arc₀.reduce P k _).map _ = (Arc₀.reduce P k _).map _
  apply congrArg (Arc₀.reduce P k _).map
  apply Subtype.ext
  rw [P.homBasis_apply, pow_zero, one_mul, Pigments.dotted, he,
    Finset.prod_insert (by simpa only [Finset.mem_singleton] using hd),
    Finset.prod_singleton, ho, ho]
  change decode (k := k) P ((cutWeb s).dotMat P p₀ * (cutWeb s).dotMat P p₂) =
    P.lam (a.perm⁻¹ * a.perm) * (P.dot p₀ * P.dot p₂)
  rw [inv_mul_cancel, ← encode_dot (k := k) P ((side s).evenPerm adjacent),
    ← encode_dot (k := k) P ((side s).evenPerm adjacent), ← encode_product, decode_encode]
  calc
    _ = P.lam 1 * (P.dot p₀ * P.dot p₂) * (P.lam 1 * P.theta) := by ring
    _ = _ := by rw [P.lam_one_mul_theta, mul_one]

section Field

variable {K : Type} [Field K] [Algebra K R] (h : Transcendental K P.teeVal)

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem flip_pair_val_ne_zero (s : Bool) :
    ((flipLetter P h s).comp (oppositeLetter P h s)).val ≠ 0 := by
  classical
  intro hz
  rw [flip_pair] at hz
  have hadd : (place P h s s 2 (dotFoam P s p₀ + dotFoam P s p₂)).val =
      (place P h s s 2 (dotFoam P s p₀)).val + (place P h s s 2 (dotFoam P s p₂)).val := by
    let a := Matching.toArc P K adjacent (side s)
    let f := (Arc₀.reduce P K _).mapLinearMap K ∘ₗ decodeArc P a a 2
    simp only [place_val]
    exact map_add f _ _
  rw [hadd, place_dot, place_dot] at hz
  let a := Matching.toArc P K adjacent (side s)
  let S := ({Quotient.mk (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)) p₀} : Finset _)
  let U := ({Quotient.mk (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)) p₂} : Finset _)
  have hne : U ≠ S := fun hh =>
    (show p₂ ≠ p₀ by decide) (diagonal_cycle_injective P a (Finset.singleton_injective hh))
  let b := Arc₀.dotted₀Basis h a a
  have hd (V : Finset (Quotient (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))) :
      Arc₀.dotted₀ h a a V = b V := (Module.Basis.mk_apply _ _ _).symm
  change Arc₀.dotted₀ h a a S + Arc₀.dotted₀ h a a U = 0 at hz
  rw [hd S, hd U] at hz
  have hh := congrArg (b.coord S) hz
  simp only [map_add, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne), add_zero] at hh
  exact one_ne_zero hh

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem flip_val_ne_zero (s : Bool) : (flipLetter P h s).val ≠ 0 := by
  intro hz
  apply flip_pair_val_ne_zero P h s
  change (Gl2.Annular.matchingDisk h adjacent).compL (side s) (side (!s)) (side s)
    (oppositeLetter P h s).val (flipLetter P h s).val = 0
  rw [hz, map_zero]

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem opposite_val_ne_zero (s : Bool) : (oppositeLetter P h s).val ≠ 0 := by
  cases s
  · exact flip_val_ne_zero P h true
  · exact flip_val_ne_zero P h false

/-- The alternating path with two bars per step and the original starting matching as its
end (X 4001–4007). -/
def alternatingPairs (s : Bool) : ℕ → Path (Gl2.Annular.matchingDisk h adjacent) (side s) (side s)
  | 0 => .nil _
  | n + 1 => .cons (flipLetter P h s) (Nat.zero_lt_succ 0)
      (.cons (oppositeLetter P h s) (by cases s <;> exact Nat.zero_lt_succ 0) (alternatingPairs s n))

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem alternatingPairs_nonzero (s : Bool) (n : ℕ) :
    (alternatingPairs P h s n).Nonzero := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨flip_val_ne_zero P h s, opposite_val_ne_zero P h s, ih⟩

/-- A maximal alternating tensor is based at a specified matching, with its identity in the
coefficient slot (X 4001–4007). -/
def alternatingWord (s : Bool) (n : ℕ) : Word (Gl2.Annular.matchingDisk h adjacent) :=
  cyclic _ (⟨0, (Gl2.Annular.matchingDisk h adjacent).id (side s), (Gl2.Annular.matchingDisk h adjacent).id_deg (side s)⟩ : Arrow (Gl2.Annular.matchingDisk h adjacent) (side s) (side s))
    (alternatingPairs P h s n)

/-- The first product of consecutive saddles with the based coefficient retained (X 4005–4007). -/
def firstPairWord (s : Bool) (n : ℕ) : Word (Gl2.Annular.matchingDisk h adjacent) :=
  cyclic _ (⟨0, (Gl2.Annular.matchingDisk h adjacent).id (side s), (Gl2.Annular.matchingDisk h adjacent).id_deg (side s)⟩ : Arrow (Gl2.Annular.matchingDisk h adjacent) (side s) (side s))
    (.cons ((flipLetter P h s).comp (oppositeLetter P h s))
      (by cases s <;> exact Nat.zero_lt_succ 1) (alternatingPairs P h s n))

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem firstPairWord_nonzero (s : Bool) (n : ℕ) : tensor _ (firstPairWord P h s n) ≠ 0 := by
  apply tensor_ne_zero
  · let a := Matching.toArc P K adjacent (side s)
    change 𝟙 ((Arc₀.reduce P K _).obj a) ≠ 0
    rw [← Gl2.Annular.dotted_empty_id h a]
    simpa only [Arc₀.dotted₀Basis, Module.Basis.mk_apply] using
      (Arc₀.dotted₀Basis h a a).ne_zero ∅
  · exact ⟨flip_pair_val_ne_zero P h s, alternatingPairs_nonzero P h s n⟩

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
/-- In every positive even length, the outgoing differential is injective on the span of
the two alternating four-foot tensors. The proof separates the first internal faces by the
original matching in the cyclic coefficient (X 4001–4007). -/
theorem alternating_boundary_independent (n : ℕ) {x y : K}
    (hd : x • boundary _ (tensor _ (alternatingWord P h false (n + 1))) +
      y • boundary _ (tensor _ (alternatingWord P h true (n + 1))) = 0) : x = 0 ∧ y = 0 := by
  let keep := fun slots : List ((Gl2.Annular.matchingDisk h adjacent).Obj × ℕ) => (slots.take 2).map Prod.snd = [0, 2]
  classical
  have fac (s : Bool) :
      projectSlots keep (boundary _ (tensor _ (alternatingWord P h s (n + 1)))) =
        -tensor _ (firstPairWord P h s n) := by
    let C := Gl2.Annular.matchingDisk h adjacent
    let g : Arrow C (side s) (side s) := ⟨0, C.id (side s), C.id_deg (side s)⟩
    exact first_internal_face g rfl (flipLetter P h s) rfl (oppositeLetter P h s)
      (by cases s <;> rfl) (alternatingPairs P h s n)
  have hs := congrArg (projectSlots keep) hd
  simp only [map_add, map_smul, map_zero, fac, smul_neg, ← neg_add, neg_eq_zero] at hs
  refine smul_tensor_add_eq_zero ?_ (firstPairWord_nonzero P h false n)
    (firstPairWord_nonzero P h true n) hs
  intro he
  have hb := congrArg (fun l => l.head?.map Prod.fst) he
  have hside : side false = side true := Option.some.inj hb
  have hσ := congrArg (fun a : Matching 2 => a.σ 0) hside
  exact (show adjacent.σ 0 ≠ nested.σ 0 by decide) hσ

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
/-- The two alternating columns remain independent after applying the differential of the
actual relative normalized matching complex (X 4005–4007). -/
theorem normalized_alternating_boundary_independent (n : ℕ) {x y : K}
    (hd : let ins := Gl2.Annular.normalizedInsert h adjacent
      (Gl2.Annular.normalizedComplex h adjacent).d
        (x • ins.f (tensor _ (alternatingWord P h false (n + 1))) +
         y • ins.f (tensor _ (alternatingWord P h true (n + 1)))) = 0) :
    x = 0 ∧ y = 0 := by
  let ins := Gl2.Annular.normalizedInsert h adjacent
  let proj := Gl2.Annular.normalizedProject h adjacent
  have hleft : Function.LeftInverse proj.f ins.f := fun z =>
    LinearMap.congr_fun (Unreduced.relativeProject_insert (Gl2.Annular.matchingDisk h adjacent)) z
  have comm (z : Chains (Gl2.Annular.matchingDisk h adjacent)) :
      (Gl2.Annular.normalizedComplex h adjacent).d (ins.f z) = ins.f (boundary _ z) :=
    (LinearMap.congr_fun ins.comm z).symm
  apply alternating_boundary_independent P h n
  apply hleft.injective
  change (Gl2.Annular.normalizedComplex h adjacent).d
    (x • ins.f (tensor _ (alternatingWord P h false (n + 1))) +
     y • ins.f (tensor _ (alternatingWord P h true (n + 1)))) = 0 at hd
  rw [map_add, map_smul, comm, map_smul, comm] at hd
  let F : Chains (Gl2.Annular.matchingDisk h adjacent) →ₗ[K]
      (Gl2.Annular.normalizedComplex h adjacent).V := ins.f
  change F (x • boundary _ (tensor _ (alternatingWord P h false (n + 1))) +
    y • boundary _ (tensor _ (alternatingWord P h true (n + 1)))) = F 0
  rw [map_zero, map_add, map_smul, map_smul]
  exact hd

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem flip_circleCount (s : Bool) : (side s).circleCount (side (!s)) = 1 := by
  classical
  let p := (side s).evenPerm (side (!s))
  have hs : p.SameCycle p₀ p₂ := ⟨1, by cases s <;> decide⟩
  have he (x : Matching.Evens 2) : x = p₀ ∨ x = p₂ := by
    rcases x with ⟨i, hi⟩
    fin_cases i
    · exact Or.inl rfl
    · exact (by decide : ¬ Even (1 : ℕ)) hi |>.elim
    · exact Or.inr rfl
    · exact (by decide : ¬ Even (3 : ℕ)) hi |>.elim
  let u : Unique (Quotient (Equiv.Perm.SameCycle.setoid p)) := {
    default := Quotient.mk _ p₀
    uniq := fun x => Quotient.inductionOn x fun y =>
      (he y).elim (fun e => by rw [e]) (fun e => by rw [e]; exact Quotient.sound hs.symm) }
  rw [← Matching.card_cycles_evenPerm, Nat.card_eq_fintype_card]
  exact @Fintype.card_unique _ u _

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem weight_one_diag (a : Matching 2) :
    ((Gl2.Annular.matchingDisk h adjacent).Hom a a).deg 0 1 = ⊥ := by
  change Arc₀.homDeg h (Matching.toArc P K adjacent a) (Matching.toArc P K adjacent a) 1 = ⊥
  rw [← Submodule.finrank_eq_zero, Matching.finrank_homDeg_toArc, Matching.circleCount_self]
  decide

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem weight_one_flip (s : Bool) :
    ((Gl2.Annular.matchingDisk h adjacent).Hom (side s) (side (!s))).deg 0 1 =
      Submodule.span K {(flipLetter P h s).val} := by
  apply eq_span_singleton_of_mem_of_finrank_eq_one _ (flipLetter P h s).homogeneous
    (flip_val_ne_zero P h s)
  change Module.finrank K (Arc₀.homDeg h (Matching.toArc P K adjacent (side s))
    (Matching.toArc P K adjacent (side (!s))) 1) = 1
  rw [Matching.finrank_homDeg_toArc, flip_circleCount]
  decide

local notation "D₄" => Gl2.Annular.matchingDisk h adjacent

private theorem side_injective : Function.Injective side := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · have he := congrArg (fun m : Matching 2 => m.σ 0) hab
    exact (show adjacent.σ 0 ≠ nested.σ 0 by decide) he |>.elim
  · have he := congrArg (fun m : Matching 2 => m.σ 0) hab
    exact (show nested.σ 0 ≠ adjacent.σ 0 by decide) he |>.elim
  · rfl

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem weight_one_diag_zero {a : Matching 2} (g : Arrow D₄ a a) (hg : g.weight = 1) :
    g = Arrow.zero (C := D₄) a a 1 := by
  apply Hochschild.Arrow.ext hg
  have hval := g.homogeneous
  rw [hg] at hval
  change g.val ∈ ((D₄).Hom a a).deg 0 1 at hval
  rwa [weight_one_diag P h a, Submodule.mem_bot] at hval

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem weight_one_scalar (s : Bool) (g : Arrow D₄ (side s) (side (!s)))
    (hg : g.weight = 1) : ∃ c : K, g = (flipLetter P h s).smul c := by
  have hval := g.homogeneous
  rw [hg] at hval
  change g.val ∈ ((D₄).Hom (side s) (side (!s))).deg 0 1 at hval
  rw [weight_one_flip P h s] at hval
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hval
  exact ⟨c, Hochschild.Arrow.ext hg hc.symm⟩

private theorem pathFirst {a b : (D₄).Obj} (p : Path D₄ a b) :
    (∃ e : a = b, p = e ▸ .nil a) ∨
      ∃ (c : (D₄).Obj) (g : Arrow D₄ a c) (hg : 0 < g.weight) (q : Path D₄ c b), p = .cons g hg q := by
  cases p with
  | nil a => exact Or.inl ⟨rfl, rfl⟩
  | cons g hg q => exact Or.inr ⟨_, g, hg, q, rfl⟩

private theorem Path.weight_eq_length_split {a b c : (D₄).Obj} {g : Arrow D₄ a b}
    {hg : 0 < g.weight} {p : Path D₄ b c} (he : (Path.cons g hg p).weight = (Path.cons g hg p).length) :
    g.weight = 1 ∧ p.weight = p.length := by
  have hle := p.length_le_weight
  simp only [Path.weight, Hochschild.Path.length] at he
  omega

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem closed_alternating_span (s : Bool) (p : Path D₄ (side s) (side s))
    (hp : p.weight = p.length) (g : Arrow D₄ (side s) (side s))
    (pre : Path D₄ (side s) (side s)) :
    tensor D₄ (cyclic D₄ g (pre.append p)) = 0 ∨
      ∃ (c : K) (n : ℕ), p.length = 2 * n ∧
        tensor D₄ (cyclic D₄ g (pre.append p)) =
          c • tensor D₄ (cyclic D₄ g (pre.append (alternatingPairs P h s n))) := by
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing p pre with
  | ind n ih =>
    rcases pathFirst P h p with ⟨e, he⟩ | ⟨b, f, hf, tail, rfl⟩
    · cases he
      exact Or.inr ⟨1, 0, hn.symm, (one_smul _ _).symm⟩
    obtain ⟨hf1, htail⟩ := Path.weight_eq_length_split P h hp
    obtain ⟨t, rfl⟩ := side_surjective b
    by_cases hts : t = s
    · subst t
      left
      have hf0 := weight_one_diag_zero P h f hf1
      cases hf0
      have e := tensor_bar_smul D₄ 0 g pre (Arrow.zero (C := D₄) (side s) (side s) 1) hf tail
      simpa [barSlot, Arrow.smul, Arrow.zero] using e
    have ht : t = !s := by cases t <;> cases s <;> simp_all
    subst t
    obtain ⟨cf, hcf⟩ := weight_one_scalar P h s f hf1
    rcases pathFirst P h tail with ⟨e, _⟩ | ⟨b, u, hu, q, rfl⟩
    · have he := side_injective e
      cases s <;> contradiction
    obtain ⟨hu1, hq⟩ := Path.weight_eq_length_split P h htail
    obtain ⟨t, rfl⟩ := side_surjective b
    by_cases hts : t = !s
    · subst t
      left
      have hu0 := weight_one_diag_zero P h u hu1
      cases hu0
      have e := tensor_bar_smul D₄ 0 g (pre.append (.cons f hf (.nil _)))
        (Arrow.zero (C := D₄) (side (!s)) (side (!s)) 1) hu q
      have ha := Hochschild.Path.append_assoc pre (.cons f hf (.nil _))
        (.cons ((Arrow.zero (C := D₄) (side (!s)) (side (!s)) 1).smul 0) hu q)
      have e' := e.trans (zero_smul K _)
      have hread := congrArg (fun p => tensor D₄ (cyclic D₄ g p)) ha
      let z := Arrow.zero (C := D₄) (side (!s)) (side (!s)) 1
      have hz : z.smul 0 = z := Hochschild.Arrow.ext rfl (zero_smul K z.val)
      have he := hread.symm.trans e'
      change tensor D₄ (cyclic D₄ g (pre.append (.cons f hf (.cons (z.smul 0) hu q)))) = 0 at he
      have hz' :
          (⟨z.smul 0, hu⟩ : {a : Arrow D₄ (side (!s)) (side (!s)) // 0 < a.weight}) = ⟨z, hu⟩ :=
        Subtype.ext hz
      exact (congrArg (fun a => tensor D₄ (cyclic D₄ g (pre.append (.cons f hf (.cons a.val a.2 q)))))
        hz').symm.trans he
    have ht : t = s := by cases t <;> cases s <;> simp_all
    subst t
    have hcu : ∃ cu : K, u = (oppositeLetter P h s).smul cu := by
      cases s
      · exact weight_one_scalar P h true u hu1
      · exact weight_one_scalar P h false u hu1
    obtain ⟨cu, hcu⟩ := hcu
    have hover : (q.length : ℕ) < n := by simp only [Hochschild.Path.length] at hn; omega
    have hr := ih q.length hover q hq (pre.append (alternatingPairs P h s 1)) rfl
    have hf0 : 0 < (flipLetter P h s).weight := Nat.zero_lt_succ 0
    have hu0 : 0 < (oppositeLetter P h s).weight := by cases s <;> exact Nat.zero_lt_succ 0
    cases hcf
    cases hcu
    have hread :
        tensor D₄ (cyclic D₄ g (pre.append (.cons ((flipLetter P h s).smul cf) hf
          (.cons ((oppositeLetter P h s).smul cu) hu q)))) =
          (cf * cu) • tensor D₄ (cyclic D₄ g ((pre.append (alternatingPairs P h s 1)).append q)) := by
      have hassoc := Hochschild.Path.append_assoc pre (alternatingPairs P h s 1) q
      have hfread := tensor_bar_smul D₄ cf g pre (flipLetter P h s) hf0
        (.cons ((oppositeLetter P h s).smul cu) hu q)
      have huread := tensor_bar_smul D₄ cu g (pre.append (.cons (flipLetter P h s) hf0 (.nil _)))
        (oppositeLetter P h s) hu0 q
      have hs₀ := Hochschild.Path.append_assoc (C := D₄) pre
        (.cons (flipLetter P h s) hf0 (.nil _))
        (.cons ((oppositeLetter P h s).smul cu) hu q)
      have hs₁ := Hochschild.Path.append_assoc (C := D₄) pre
        (.cons (flipLetter P h s) hf0 (.nil _)) (.cons (oppositeLetter P h s) hu0 q)
      have huread' :
          tensor D₄ (cyclic D₄ g (pre.append (.cons (flipLetter P h s) hf0
            (.cons ((oppositeLetter P h s).smul cu) hu q)))) =
          cu • tensor D₄ (cyclic D₄ g ((pre.append (alternatingPairs P h s 1)).append q)) := by
        exact (congrArg (fun p => tensor D₄ (cyclic D₄ g p)) hs₀).symm.trans
          (huread.trans (congrArg (fun p => cu • tensor D₄ (cyclic D₄ g p))
            (hs₁.trans hassoc.symm)))
      exact hfread.trans ((congrArg (cf • ·) huread').trans (smul_smul _ _ _))
    rw [hread]
    rcases hr with hr | ⟨c, m, hm, hc⟩
    · exact Or.inl (by rw [hr, smul_zero])
    · refine Or.inr ⟨cf * cu * c, m + 1, ?_, ?_⟩
      · simp only [Hochschild.Path.length] at hn
        omega
      · rw [hc, smul_smul]
        exact congrArg (fun p => (cf * cu * c) • tensor D₄ (cyclic D₄ g p))
          (Hochschild.Path.append_assoc pre (alternatingPairs P h s 1) (alternatingPairs P h s m))

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
private theorem maximal_word (w : Word D₄) (hq : w.degree.1 + w.degree.2 = 0) :
    tensor D₄ w = 0 ∨ ∃ (s : Bool) (c : K) (n : ℕ), w.2.path.length = 2 * n ∧
      tensor D₄ w = c • tensor D₄ (alternatingWord P h s n) := by
  rcases w with ⟨a, b, g, p⟩
  have hwp := p.length_le_weight
  simp only [Word.degree, OpenWord.hdeg, OpenWord.weight] at hq
  have hg : g.weight = 0 := by omega
  have hp : p.weight = p.length := by omega
  by_cases hab : b = a
  · subst b
    obtain ⟨s, rfl⟩ := side_surjective a
    let u : Arrow D₄ (side s) (side s) := ⟨0, (D₄).id (side s), (D₄).id_deg (side s)⟩
    have hval := g.homogeneous
    rw [hg, Nat.cast_zero, Gl2.Annular.matching_hom_self_zero h adjacent] at hval
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hval
    have he : g = u.smul c := Hochschild.Arrow.ext hg hc.symm
    have hr := closed_alternating_span P h s p hp u (.nil _)
    change tensor D₄ (cyclic D₄ g p) = 0 ∨ ∃ t d n, p.length = 2 * n ∧
      tensor D₄ (cyclic D₄ g p) = d • tensor D₄ (alternatingWord P h t n)
    rw [he, tensor_coeff_smul D₄ c u p]
    rcases hr with hz | ⟨d, n, hn, hh⟩
    · exact Or.inl ((congrArg (c • ·) hz).trans (smul_zero c))
    · exact Or.inr ⟨s, c * d, n, hn, (congrArg (c • ·) hh).trans (smul_smul _ _ _)⟩
  · left
    have hval := g.homogeneous
    rw [hg, Nat.cast_zero, Gl2.Annular.matching_hom_zero_of_ne h adjacent b a hab,
      Submodule.mem_bot] at hval
    let z := Arrow.zero (C := D₄) b a 0
    have he : g = z.smul 0 := Hochschild.Arrow.ext hg (hval.trans (zero_smul K z.val).symm)
    change tensor D₄ (cyclic D₄ g p) = 0
    rw [he, tensor_coeff_smul D₄ 0 z p, zero_smul]

omit [Fintype E] [DecidableEq E] [CommRing k] [Algebra k R] in
/-- The outgoing differential on every positive maximal-length homogeneous space of the
four-foot cyclic complex is injective (X 4001–4007). -/
theorem maximal_boundary_injective {i q : ℤ} (hδ : i + q = 0) (hi : i < 0)
    (x : Chains D₄) (hx : x ∈ degree D₄ i q) (hd : boundary D₄ x = 0) : x = 0 := by
  let n := (-i).toNat / 2 - 1
  let p := tensor D₄ (alternatingWord P h false (n + 1))
  let r := tensor D₄ (alternatingWord P h true (n + 1))
  have hspan : degree D₄ i q ≤ Submodule.span K {p, r} := by
    rw [degree, Submodule.map_le_iff_le_comap, rawDegree]
    apply Submodule.span_le.2
    rintro _ ⟨w, hw, rfl⟩
    change tensor D₄ w ∈ Submodule.span K {p, r}
    rcases maximal_word P h w (by rwa [hw]) with hz | ⟨s, c, m, hm, he⟩
    · rw [hz]
      exact Submodule.zero_mem _
    have hlen : (w.2.path.length : ℤ) = -i := by
      have hh := congrArg Prod.fst hw
      change -(w.2.path.length : ℤ) = i at hh
      omega
    have hn : m = n + 1 := by dsimp [n]; omega
    rw [he, hn]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    cases s
    · exact Set.mem_insert p _
    · exact Set.mem_insert_of_mem _ rfl
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hspan hx)
  have hzero := alternating_boundary_independent P h n (by simpa only [map_add, map_smul, p, r] using hd)
  simp [hzero.1, hzero.2]

end Field

end ExoticS4.Spikes.AnnularSaddles
