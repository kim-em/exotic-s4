module

public import ExoticS4.Lib.Gl2.Tangle.MatchingFibre
public import ExoticS4.Lib.Annular.RelativeChains
public import ExoticS4.Lib.Homological.Hochschild.SlotProjection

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

end ExoticS4.Spikes.AnnularSaddles
