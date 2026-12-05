/-
Realizing the graded arc lattice by actual matching foams (F l.1201-1211, 1229-1231).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingLattice

/-! # Actual foam representatives of arc generators

The undotted generators are built by merging saddles, and dots and the local
three-dotted sphere supply the rest of the graded arc lattice. The reverse
inclusion, that every generated foam has integral arc coordinates, is separate.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MatchingModel

open Equiv CategoryTheory Web

variable {O : Type} [Fintype O] [DecidableEq O]
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

/-- The quantum degree of an undotted matching foam (F l.1229-1231). -/
def undottedDegree (π : Perm O) : ℤ :=
  (Fintype.card O : ℤ) - TauCeti.orbitCount π

omit [DecidableEq O] [Invertible (2 : R)] [CommRing k] [Algebra k R] in
@[simp] theorem undottedDegree_one : undottedDegree (1 : Perm O) = 0 := by
  simp [undottedDegree, TauCeti.orbitCount_one, Nat.card_eq_fintype_card]

/-- An undotted generator is realized by a sequence of merging saddles of its
actual quantum degree. No normal-form assumption is used (F l.1229-1231). -/
theorem isFoam_undotted (π a : Perm O) :
    IsFoam P k (web a) (web (a * π⁻¹)) (undottedDegree π)
      (encode (k := k) P (P.lam π)) := by
  induction hn : π.support.card using Nat.strong_induction_on generalizing π a with
  | ind n ih =>
    by_cases hπ : π = 1
    · simpa only [hπ, inv_one, mul_one, undottedDegree_one, encode_identity P a] using
        (IsFoam.id (P := P) (k := k) (web a))
    · obtain ⟨p, hp⟩ : ∃ p, π p ≠ p :=
        Classical.not_forall.mp (fun h => hπ (Equiv.ext h))
      have hrec := ih _ (hn ▸ Perm.card_support_swap_mul hp)
        (swap p (π p) * π) a rfl
      have hsep : ¬ (swap p (π p) * π).SameCycle p (π p) :=
        fun h => hp (h.eq_of_left (by simp [Function.IsFixedPt])).symm
      have hcount := TauCeti.orbitCount_swap_mul_of_sameCycle hp.symm
        (show π.SameCycle p (π p) from ⟨1, by simp⟩)
      have hdeg : undottedDegree (swap p (π p) * π) + 1 = undottedDegree π := by
        simp only [undottedDegree, hcount, Nat.cast_add, Nat.cast_one]
        omega
      have hfoam := (hrec.comp (IsFoam.saddle
        (web (a * (swap p (π p) * π)⁻¹)) p (π p) hp.symm)).of_eq hdeg
      have hlam := P.lam_mul_lam_swap_mul_theta_of_not_sameCycle
        (swap p (π p) * π) hp.symm hsep
      rw [← encode_saddle (k := k) P _ hp.symm, ← encode_product, hlam] at hfoam
      convert hfoam using 1
      · simp [web, Web.surgery, mul_inv_rev, ← mul_assoc]
      · simp [← mul_assoc]

/-- The undotted representative between any specified matching endpoints. -/
theorem isFoam_undotted_between (a b : Arc P k O) :
    IsFoam P k (web a.perm) (web b.perm) (undottedDegree (b.perm⁻¹ * a.perm))
      (encode (k := k) P (P.lam (b.perm⁻¹ * a.perm))) := by
  simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using
    isFoam_undotted (k := k) P (b.perm⁻¹ * a.perm) a.perm

/-- Right dot multiplication of arc functions is the actual dot foam. -/
theorem encode_mul_dot (f : ColFun O R) (b : Perm O) (p : O) :
    encode (k := k) P (f * P.dot p) =
      encode (k := k) P f ⬝ (web b).dotMat P p := by
  simp [encode_apply, Web.dotMat, chi_pos (adm b _),
    Matrix.diagonal_mul_diagonal, mul_assoc]

/-- Adding a dot to an actual representative raises its quantum degree by two. -/
theorem isFoam_mul_dot {a b : Perm O} {d : ℤ} {f : ColFun O R}
    (hf : IsFoam P k (web a) (web b) d (encode (k := k) P f)) (p : O) :
    IsFoam P k (web a) (web b) (d + 2) (encode (k := k) P (f * P.dot p)) := by
  simpa only [encode_mul_dot P f b p] using hf.comp (IsFoam.dot (web b) p)

omit [DecidableEq O] in
/-- The degree-four parameter acts on representatives by the actual local sphere. -/
theorem encode_tee (f : ColFun O R) :
    encode (k := k) P (P.tee * f) = P.teeVal • encode (k := k) P f := by
  simp [encode_apply, ← Matrix.diagonal_smul, smul_eq_mul,
    Pigments.teeVal, Pigments.tee, mul_left_comm]

/-- Multiplying by T is realized by the local three-dotted sphere, even when
there are no strands (F l.1196-1197, 1221-1227). -/
theorem isFoam_mul_tee {a b : Perm O} {d : ℤ} {f : ColFun O R}
    (hf : IsFoam P k (web a) (web b) d (encode (k := k) P f)) :
    IsFoam P k (web a) (web b) (d + 4) (encode (k := k) P (P.tee * f)) := by
  simpa only [encode_tee] using hf.tee_mul P

/-- A list of dots is realized in its actual quantum degree. -/
theorem isFoam_dotList {a b : Perm O} {d : ℤ} {f : ColFun O R}
    (hf : IsFoam P k (web a) (web b) d (encode (k := k) P f)) (l : List O) :
    IsFoam P k (web a) (web b) (d + 2 * l.length)
      (encode (k := k) P (f * (l.map P.dot).prod)) := by
  induction l generalizing d f with
  | nil => simpa using hf
  | cons p l ih =>
    simpa only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, mul_add, mul_one, ← add_assoc, mul_assoc,
      add_right_comm d 2 (2 * (l.length : ℤ))] using
      ih (isFoam_mul_dot P hf p)

/-- A power of T is represented by a composite of local spheres. -/
theorem isFoam_tee_pow {a b : Perm O} {d : ℤ} {f : ColFun O R}
    (hf : IsFoam P k (web a) (web b) d (encode (k := k) P f)) (j : ℕ) :
    IsFoam P k (web a) (web b) (d + 4 * j)
      (encode (k := k) P (P.tee ^ j * f)) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    simpa only [pow_succ', mul_assoc, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_assoc] using isFoam_mul_tee P ih

/-- Every monomial spanning a homogeneous arc Hom has an actual foam
representative in the same degree (F l.1206-1211, 1229-1231). -/
theorem isFoam_monomial (a b : Arc P k O) (l : List O) (j : ℕ) :
    IsFoam P k (web a.perm) (web b.perm)
      (undottedDegree (b.perm⁻¹ * a.perm) + 2 * (l.length + 2 * j))
      (encode (k := k) P (P.lam (b.perm⁻¹ * a.perm) *
        (P.tee ^ j * (l.map P.dot).prod))) := by
  convert isFoam_tee_pow P (isFoam_dotList P (isFoam_undotted_between P a b) l) j using 1
  · ring
  · simp only [mul_left_comm]

/-- Every homogeneous arc function is represented by an actual generated foam.
This is the constructive inclusion in the matching comparison, before T = 0. -/
theorem gradedHom_le_foam (a b : Arc P k O) (n : ℕ) :
    P.gradedHom k (b.perm⁻¹ * a.perm) n ≤
      (foamSub P k (web a.perm) (web b.perm)
        (undottedDegree (b.perm⁻¹ * a.perm) + 2 * n)).comap (encode (k := k) P) := by
  rw [Pigments.gradedHom, Submodule.map_le_iff_le_comap,
    Pigments.dotDeg, Submodule.span_le]
  rintro _ ⟨l, j, rfl, rfl⟩
  simpa only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, mem_foamSub,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using isFoam_monomial P a b l j

open Classical in
/-- The entire graded arc lattice lies in the normalized actual foam lattice.
In particular this holds on the noncrossing matching family used by Route S. -/
theorem arcDegree_le_decodedFoamSub (a b : Arc P k O) (d : ℤ) :
    arcDegree P a b d ≤ decodedFoamSub P a b d := by
  refine iSup_le fun n => ?_
  split_ifs with hd
  · intro f hf
    refine ⟨encode (k := k) P f, ?_, decode_encode P f⟩
    simpa only [SetLike.mem_coe, Submodule.mem_comap, hd, undottedDegree, TauCeti.orbitCount_def,
      Nat.card_eq_fintype_card] using gradedHom_le_foam P a b n hf
  · exact bot_le

/-- The graded arc lattice embeds in the actual homogeneous foam module.
The formula is the same normalization used for identities and composition. -/
def arcToFoam (a b : Arc P k O) (d : ℤ) :
    arcDegree P a b d →ₗ[k] foamSub P k (web a.perm) (web b.perm) d :=
  LinearMap.codRestrict _ ((encode (k := k) P).comp (arcDegree P a b d).subtype)
    fun f => by
      obtain ⟨M, hM, heq⟩ := arcDegree_le_decodedFoamSub P a b d f.property
      simpa only [SetLike.mem_coe, LinearMap.comp_apply, Submodule.subtype_apply, ← heq,
        encode_decode P hM.supported] using hM

@[simp] theorem arcToFoam_val (a b : Arc P k O) (d : ℤ) (f : arcDegree P a b d) :
    (arcToFoam P a b d f).val = encode (k := k) P f.val := rfl

/-- No arc morphism is lost by the actual foam representative map. -/
theorem arcToFoam_injective (a b : Arc P k O) (d : ℤ) :
    Function.Injective (arcToFoam P a b d) := by
  intro f g h
  exact Subtype.ext (encode_injective P (congrArg Subtype.val h))

/-- Surjectivity of the concrete comparison map is exactly the remaining
integrality assertion, at fixed matching endpoints and quantum degree. -/
theorem arcToFoam_surjective_iff (a b : Arc P k O) (d : ℤ) :
    Function.Surjective (arcToFoam P a b d) ↔
      decodedFoamSub P a b d ≤ arcDegree P a b d := by
  constructor
  · intro h f hf
    obtain ⟨M, hM, rfl⟩ := hf
    obtain ⟨g, hg⟩ := h ⟨M, hM⟩
    have hval : encode (k := k) P g.val = M := congrArg Subtype.val hg
    simpa only [← hval, decode_encode] using g.property
  · intro h M
    refine ⟨⟨decode (k := k) P M.val, h ⟨M.val, M.property, rfl⟩⟩, ?_⟩
    exact Subtype.ext (encode_decode P M.property.supported)

/-- The matching comparison now requires only the upper inclusion: integral
arc coordinates for every actual generated foam on the chosen object family. -/
theorem normalFormOn_iff {I : Type} (A : I → Arc P k O) :
    NormalFormOn P A ↔ ∀ (a b : I) (d : ℤ),
      decodedFoamSub P (A a) (A b) d ≤ arcDegree P (A a) (A b) d := by
  exact ⟨fun h a b d => (h a b d).le,
    fun h a b d => le_antisymm (h a b d) (arcDegree_le_decodedFoamSub P (A a) (A b) d)⟩

/-- Equivalently, on any specified family it remains to prove surjectivity of
an already defined injective graded comparison map. -/
theorem normalFormOn_iff_surjective {I : Type} (A : I → Arc P k O) :
    NormalFormOn P A ↔ ∀ (a b : I) (d : ℤ),
      Function.Surjective (arcToFoam P (A a) (A b) d) := by
  simp only [normalFormOn_iff, arcToFoam_surjective_iff]

/-- The remaining comparison obligation involves only crossingless matchings. -/
theorem matchingNormalForm_iff_surjective {m : ℕ} (r : Matching m) :
    MatchingNormalForm (k := k) P r ↔ ∀ (a b : Matching m) (d : ℤ),
      Function.Surjective (arcToFoam P (Matching.toArc P k r a)
        (Matching.toArc P k r b) d) :=
  normalFormOn_iff_surjective P _

end ExoticS4.Gl2.Tangle.MatchingModel
