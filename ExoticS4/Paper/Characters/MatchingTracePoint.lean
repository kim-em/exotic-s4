module

public import ExoticS4.Paper.Characters.FiniteTrace
public import ExoticS4.Paper.Characters.MatchedPoint
public import ExoticS4.Paper.Characters.MatchingTrace
import all TauCeti.FieldTheory.RatFunc.Specialization

/-!
# Rigidity of the matched external characters with fixed knot data

The two knot constituents have constant squared traces at this stage of the proof
(X 1279–1291). The free-pair and handlebody traces are recovered and proved constant
using the generic matching pin (X 1292–1313).
-/

@[expose] public section

namespace ExoticS4.Characters.MatchedPoint

open SL2 PairTraceSquares PeripheralTrace TauCeti.RationalSpecialization

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

private theorem trace_longitude_external {B : BarGroups} {i : Fin 2} (P : KnotBarPresentation B i)
    {F : Type*} [Field F] (ρ : B.H i.castSucc →* SL₂ F) :
    tr (ρ (B.ext i.castSucc)) =
      tr (ρ (B.selfA i.castSucc) * ρ (B.long i.castSucc) *
        (ρ (B.selfA i.castSucc))⁻¹ * (ρ (B.long i.castSucc))⁻¹) := by
  rw [P.external_circle]
  rcases P.longitude with h | h
  · rw [h]
    simp only [map_mul, map_inv]
  · rw [h]
    simp only [map_mul, map_inv, trace_commutator_inv_right]

private theorem externalTrace_longitude {F : Type*} [Field F] (a b l : SL₂ F) {h half : F}
    (half_mul : half * 2 = 1) (hcomm : Commute l (a * b)) (hreg : tr (a * b) ^ 2 ≠ 4)
    (hdata : h * (tr (a * b) ^ 2 - 4) = tr l ^ 2 - 4) :
    (ofPair a b).externalTrace half h = tr (a * l * a⁻¹ * l⁻¹) := by
  have htrace := external_trace_of_isUnit a b l hcomm
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hreg))
  rw [ofPair_eq_ofTraces, externalTrace_ofTraces _ _ _ _ _ half_mul]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hreg)
  rw [← hdata] at htrace
  linear_combination -htrace

private theorem externalTrace_handle {F : Type*} [Field F] (a b : SL₂ F) {half : F}
    (half_mul : half * 2 = 1) :
    (ofPair a b).externalTrace half 1 = tr (a * b * a⁻¹ * b⁻¹) := by
  rw [ofPair_eq_ofTraces, externalTrace_ofTraces _ _ _ _ _ half_mul, SL2.trace_commutator]
  ring

private theorem trace_mem_base_of_sq {L E : Type*} [Field L] [IsAlgClosed L] [Field E] [Algebra L E]
    {a : E} (h : a ^ 2 ∈ (⊥ : Subalgebra L E)) : a ∈ (⊥ : Subalgebra L E) := by
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by decide)
  have he : (a - algebraMap L E b) * (a + algebraMap L E b) = 0 := by
    have hh := hc.symm.trans (congrArg (algebraMap L E) hb).symm
    rw [map_pow] at hh
    linear_combination hh
  rcases mul_eq_zero.mp he with hh | hh
  · exact Algebra.mem_bot.mpr ⟨b, (sub_eq_zero.mp hh).symm⟩
  · exact Algebra.mem_bot.mpr ⟨-b, by rw [map_neg, eq_neg_of_add_eq_zero_left hh]⟩

private theorem external_family_constant_of_trace_triples
    {B : BarGroups} {L : Type} [Field L] [IsAlgClosed L] (P : ∀ i, KnotBarPresentation B i)
    (handle_gen : Function.Surjective (FreeGroup.lift ![B.selfA 2, B.selfB 2]))
    (ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t : Fin 4 → AlgebraicClosure (RatFunc L))
    (hρ : ∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      tr (ρ i w.eval) ^ 2)
    (hfixed : ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
      ∃ a : L, r i.castSucc (.piece j w) = RatFunc.C a)
    (hm : PolygonMatched B (fun i g ↦ tr (ρ i g) ^ 2) t)
    (htr : let σ := (algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L))).comp RatFunc.C
      ∀ i, (∃ a : L, σ a = tr (ρ i (B.selfA i)) ^ 2) ∧
        (∃ b : L, σ b = tr (ρ i (B.selfB i)) ^ 2) ∧
        (∃ c : L, σ c = tr (ρ i (B.selfA i) * ρ i (B.selfB i)) ^ 2)) :
    ∀ i w, ∃ a : L, r i w = RatFunc.C a := by
  let E := AlgebraicClosure (RatFunc L)
  let I : RatFunc L →+* E := algebraMap _ _
  let σ := I.comp RatFunc.C
  let _ : Algebra L E := σ.toAlgebra
  let S : Subalgebra L E := ⊥
  let ga (i : Fin 3) := ρ i (B.selfA i)
  let gb (i : Fin 3) := ρ i (B.selfB i)
  have mem_a (i : Fin 3) : tr (ga i) ∈ S := trace_mem_base_of_sq (Algebra.mem_bot.mpr (htr i).1)
  have mem_b (i : Fin 3) : tr (gb i) ∈ S := trace_mem_base_of_sq (Algebra.mem_bot.mpr (htr i).2.1)
  have mem_ab (i : Fin 3) : tr (ga i * gb i) ∈ S :=
    trace_mem_base_of_sq (Algebra.mem_bot.mpr (htr i).2.2)
  have const_of_mem (i) (w : ExternalWord B i) (hw : tr (ρ i w.eval) ∈ S) :
      ∃ c : L, r i w = RatFunc.C c := by
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hw
    change σ c = _ at hc
    exact ⟨c ^ 2, I.injective
      ((hρ i w).trans ((congrArg (· ^ 2) hc).symm.trans (map_pow σ _ _).symm))⟩
  intro i w
  refine Fin.lastCases ?_ (fun i ↦ ?_) i w
  · intro w
    apply const_of_mem
    obtain ⟨v, hv⟩ := handle_gen w.eval
    let ρv := (ρ 2).comp (FreeGroup.lift ![B.selfA 2, B.selfB 2])
    have ha₀ : ρv (FreeGroup.of 0) = ga 2 := by simp [ρv, ga]
    have hb₀ : ρv (FreeGroup.of 1) = gb 2 := by simp [ρv, gb]
    rw [← hv]
    exact tr_mem_of_free_pair S ρv (ha₀.symm ▸ mem_a 2) (hb₀.symm ▸ mem_b 2)
      (by rw [ha₀, hb₀]; exact mem_ab 2) v
  · rintro (⟨j', w⟩ | ⟨⟩)
    · by_cases hj : j' = 0
      · subst j'
        obtain ⟨v, rfl⟩ := (P i).freeBasis.surjective w
        apply const_of_mem
        let ρv := ((ρ i.castSucc).comp (B.incl i.castSucc 0)).comp (P i).freeBasis.toMonoidHom
        have ha₀ : ρv (FreeGroup.of 0) = ga i.castSucc := congrArg (ρ i.castSucc) (P i).first_self
        have hb₀ : ρv (FreeGroup.of 1) = gb i.castSucc := congrArg (ρ i.castSucc) (P i).second_self
        exact tr_mem_of_free_pair S ρv (ha₀.symm ▸ mem_a _) (hb₀.symm ▸ mem_b _)
          (by rw [ha₀, hb₀]; exact mem_ab _) v
      · exact hfixed i j' w hj
    · have he (i : Fin 2) : tr (ρ i.castSucc (B.ext i.castSucc)) ^ 2 =
          if i = 0 then tr (ga 0) ^ 2 else tr (gb 0) ^ 2 := by
        fin_cases i
        · exact hm.p0.2.2.trans hm.p0.1.symm
        · exact hm.p1.2.trans hm.p1.1.symm
      apply const_of_mem
      apply trace_mem_base_of_sq
      change tr (ρ i.castSucc (B.ext i.castSucc)) ^ 2 ∈ S
      rw [he]
      split
      · exact S.pow_mem (mem_a 0) _
      · exact S.pow_mem (mem_b 0) _

private theorem sq_ne_one_of_map_trace {k L : Type*} [Field k] [Field L]
    (f : k →+* L) {q : k} {c : L} (hc : c = f (Certificate.tr q)) (ht : c ^ 2 ≠ 4) :
    q ^ 2 ≠ 1 := by
  intro hq
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hq)).symm
  have he : Certificate.tr q ^ 2 = 4 := by
    simp only [Certificate.tr, hqi]
    linear_combination 4 * hq
  apply ht
  rw [hc, ← map_pow, he, map_ofNat]

private theorem pin_external_equations {B : BarGroups} {k : Type} [Field k] [CharZero k]
    (pin : MatchedPinData k B)
    (handle_ext : B.ext 2 = B.selfA 2 * B.selfB 2 * (B.selfA 2)⁻¹ * (B.selfB 2)⁻¹) :
    let d := tr (pin.ρ 2 (B.selfA 2 * B.selfB 2))
    pin.x = 2 + pin.h * (pin.x ^ 2 + pin.y ^ 2 + pin.c ^ 2 - pin.x * pin.y * pin.c - 4) ∧
      pin.y = 2 + pin.H' * (pin.X ^ 2 + pin.Y ^ 2 + pin.C ^ 2 - pin.X * pin.Y * pin.C - 4) ∧
      pin.Y = pin.X ^ 2 + pin.x ^ 2 + d ^ 2 - pin.X * pin.x * d - 2 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination pin.eqs.first
  · linear_combination pin.eqs.second
  · have e : pin.Y = tr (pin.ρ 2 (B.ext 2)) := pin.matched.p3.2.symm
    have eX : tr (pin.ρ 2 (B.selfA 2)) = pin.X := pin.matched.p2.2
    have ex : tr (pin.ρ 2 (B.selfB 2)) = pin.x := pin.matched.p0.2.1
    rw [handle_ext, map_mul, map_mul, map_mul, map_inv, map_inv,
      SL2.trace_commutator, eX, ex, ← map_mul (pin.ρ 2)] at e
    exact e

/-- The characteristic-zero rigidity conclusion of X 1292–1313 after the squared traces
of the two link and companion pieces have been fixed. The knot field `k₀` is kept separate
from the field carrying the geometric generic pin. -/
theorem external_family_constant_of_fixed_knots
    {B : BarGroups} {k₀ : Type*} {k L : Type} [Field k₀] [IsAlgClosed k₀] [CharZero k₀]
    [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k₀ L] [Algebra k L]
    (pin : MatchedPinData k B) (P : ∀ i, KnotBarPresentation B i)
    (handle_gen : Function.Surjective (FreeGroup.lift ![B.selfA 2, B.selfB 2]))
    (handle_ext : B.ext 2 = B.selfA 2 * B.selfB 2 * (B.selfA 2)⁻¹ * (B.selfB 2)⁻¹)
    {q Q h H' : k₀} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36)
    (hdata : let f := algebraMap k₀ L
      let g := algebraMap k L
      g pin.c = f (Certificate.tr q) ∧ g pin.C = f (Certificate.tr Q) ∧
        g pin.h = f h ∧ g pin.H' = f H')
    (hgeneric : let f := algebraMap k₀ L
      let g := algebraMap k L
      AlgebraicIndependent k₀ ![g pin.x - f (Certificate.x₀ q h) -
        f q * (g pin.y - f (Certificate.y₀ q h)), g pin.X - f Q * g pin.Y])
    (hnz : pin.x ≠ 0 ∧ pin.y ≠ 0 ∧ pin.X ≠ 0 ∧ pin.Y ≠ 0 ∧ pin.c ≠ 0 ∧ pin.C ≠ 0)
    (ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t : Fin 4 → AlgebraicClosure (RatFunc L)) (s : L)
    (hρ : ∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      tr (ρ i w.eval) ^ 2)
    (hreg : ∀ i w, (r i w).denom.eval s ≠ 0)
    (hpin : ∀ i w, (r i w).eval (RingHom.id L) s = algebraMap k L (tr (pin.ρ i w.eval) ^ 2))
    (hm : PolygonMatched B (fun i g ↦ tr (ρ i g) ^ 2) t)
    (hfixed : ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
      ∃ a : L, r i.castSucc (.piece j w) = RatFunc.C a) :
    ∀ i w, ∃ a : L, r i w = RatFunc.C a := by
  let _ : CharZero L := Algebra.charZero_of_charZero k L
  let E := AlgebraicClosure (RatFunc L)
  let A := regularSubring s
  let ev := regularEval s
  let κ := RatFunc.constAt s
  let g := algebraMap k L
  let f := algebraMap k₀ L
  let J := A.subtype
  let I : RatFunc L →+* E := algebraMap _ _
  let j := I.comp J
  have hinj : Function.Injective j := I.injective.comp Subtype.val_injective
  let σ : L →+* E := I.comp RatFunc.C
  let ra (i) (w : ExternalWord B i) : A := ⟨r i w, mem_regularSubring_iff.mpr (hreg i w)⟩
  have ra_gen (i) (w : ExternalWord B i) : j (ra i w) = tr (ρ i w.eval) ^ 2 := hρ i w
  have ra_pin (i) (w : ExternalWord B i) : ev (ra i w) = g (tr (pin.ρ i w.eval) ^ 2) := hpin i w
  have jκ (v : L) : j (κ v) = σ v := rfl
  have hhalf : σ (2⁻¹) * 2 = 1 := by
    rw [← map_ofNat σ 2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : L) ≠ 0), map_one]
  choose a ha using fun i ↦ (B.self_mem i).1
  choose b hb using fun i ↦ (B.self_mem i).2
  let p (i : Fin 3) : PairTraceSquares A :=
    ⟨ra i (.piece 0 (a i)), ra i (.piece 0 (b i)), ra i (.piece 0 (a i * b i)),
      ra i (.piece 0 (a i * (b i)⁻¹))⟩
  let ga (i : Fin 3) := ρ i (B.selfA i)
  let gb (i : Fin 3) := ρ i (B.selfB i)
  have pgen (i) : (p i).map j = ofPair (ga i) (gb i) := by
    simp only [p, PairTraceSquares.map, ofPair, ra_gen, ExternalWord.eval, map_mul, map_inv, ha, hb,
      ga, gb]
  have ppin (i) : (p i).map ev = ofTraces (g (tr (pin.ρ i (B.selfA i))))
      (g (tr (pin.ρ i (B.selfB i)))) (g (tr (pin.ρ i (B.selfA i * B.selfB i)))) := by
    simp only [p, PairTraceSquares.map, ra_pin, ExternalWord.eval, map_mul, map_inv, ha, hb,
      ofTraces, tr_mul_inv, map_pow, map_sub]
  have fixed (i : Fin 2) (w : B.H i.castSucc) (hw : w ∈ (B.incl i.castSucc 1).range) :
      tr (ρ i.castSucc w) ^ 2 = σ (g (tr (pin.ρ i.castSucc w) ^ 2)) := by
    obtain ⟨v, rfl⟩ := hw
    obtain ⟨c, hc⟩ := hfixed i 1 v (by decide)
    have he := hpin i.castSucc (.piece 1 v)
    rw [hc, RatFunc.eval_C, RingHom.id_apply] at he
    simpa only [ExternalWord.eval, hc, RingHom.comp_apply, σ, he] using
      (hρ i.castSucc (.piece 1 v)).symm
  have knot_ne_last (i : Fin 2) : i.castSucc ≠ 2 := by fin_cases i <;> decide
  have gen_mer₀ : tr (ga 0 * gb 0) ^ 2 = σ (g pin.c) ^ 2 := by
    have he : tr (ρ 0 (B.selfA 0 * B.selfB 0)) ^ 2 =
        σ (g (tr (pin.ρ 0 (B.selfA 0 * B.selfB 0)) ^ 2)) :=
      fixed 0 _ (B.meridian_mem 0 (by decide))
    have ec : tr (pin.ρ 0 (B.selfA 0 * B.selfB 0)) = pin.c := pin.tr_c
    rw [ec, map_mul, map_pow, map_pow] at he
    exact he
  have gen_mer₁ : tr (ga 1 * gb 1) ^ 2 = σ (g pin.C) ^ 2 := by
    have he : tr (ρ 1 (B.selfA 1 * B.selfB 1)) ^ 2 =
        σ (g (tr (pin.ρ 1 (B.selfA 1 * B.selfB 1)) ^ 2)) :=
      fixed 1 _ (B.meridian_mem 1 (by decide))
    have ec : tr (pin.ρ 1 (B.selfA 1 * B.selfB 1)) = pin.C := pin.tr_C
    rw [ec, map_mul, map_pow, map_pow] at he
    exact he
  have hlong (i : Fin 2) :
      tr (ρ i.castSucc (B.long i.castSucc)) ^ 2 =
        σ (g (tr (pin.ρ i.castSucc (B.long i.castSucc)) ^ 2)) :=
    fixed i _ (B.long_mem i.castSucc (knot_ne_last i))
  have gen_long₀ : σ (g pin.h) * (tr (ga 0 * gb 0) ^ 2 - 4) =
      tr (ρ 0 (B.long 0)) ^ 2 - 4 := by
    have he := congrArg (σ.comp g) pin.h_def
    have el : tr (ρ 0 (B.long 0)) ^ 2 = σ (g (tr (pin.ρ 0 (B.long 0)) ^ 2)) := hlong 0
    rw [gen_mer₀, el]
    simpa only [tr, RingHom.comp_apply, map_pow, map_ofNat, map_sub, map_mul] using he
  have gen_long₁ : σ (g pin.H') * (tr (ga 1 * gb 1) ^ 2 - 4) =
      tr (ρ 1 (B.long 1)) ^ 2 - 4 := by
    have he := congrArg (σ.comp g) pin.H'_def
    have el : tr (ρ 1 (B.long 1)) ^ 2 = σ (g (tr (pin.ρ 1 (B.long 1)) ^ 2)) := hlong 1
    rw [gen_mer₁, el]
    simpa only [tr, RingHom.comp_apply, map_pow, map_ofNat, map_sub, map_mul] using he
  have gen_ext₀ : j ((p 0).externalTrace (κ (2⁻¹)) (κ (g pin.h))) = tr (ρ 0 (B.ext 0)) := by
    rw [← externalTrace_map, pgen, jκ, jκ]
    have e := externalTrace_longitude (ga 0) (gb 0) (ρ 0 (B.long 0)) hhalf
      (by simpa only [map_mul, ga, gb] using (B.long_comm 0).map (ρ 0))
      (by rw [gen_mer₀, ← map_pow, ← map_pow, ← map_ofNat σ, ← map_ofNat g];
          exact σ.injective.ne (g.injective.ne pin.generic.1)) gen_long₀
    exact e.trans (trace_longitude_external (P 0) (ρ 0)).symm
  have gen_ext₁ : j ((p 1).externalTrace (κ (2⁻¹)) (κ (g pin.H'))) = tr (ρ 1 (B.ext 1)) := by
    rw [← externalTrace_map, pgen, jκ, jκ]
    have e := externalTrace_longitude (ga 1) (gb 1) (ρ 1 (B.long 1)) hhalf
      (by simpa only [map_mul, ga, gb] using (B.long_comm 1).map (ρ 1))
      (by rw [gen_mer₁, ← map_pow, ← map_pow, ← map_ofNat σ, ← map_ofNat g];
          exact σ.injective.ne (g.injective.ne pin.generic.2.2.1)) gen_long₁
    exact e.trans (trace_longitude_external (P 1) (ρ 1)).symm
  have gen_ext₂ : j ((p 2).externalTrace (κ (2⁻¹)) 1) = tr (ρ 2 (B.ext 2)) := by
    rw [← externalTrace_map, pgen, jκ, map_one, externalTrace_handle _ _ hhalf, handle_ext]
    simp only [ga, gb, map_mul, map_inv]
  have gens (i : Fin 3) : j (p i).left = tr (ga i) ^ 2 ∧ j (p i).right = tr (gb i) ^ 2 ∧
      j (p i).product = tr (ga i * gb i) ^ 2 := by
    have e := pgen i
    exact ⟨congrArg PairTraceSquares.left e, congrArg PairTraceSquares.right e,
      congrArg PairTraceSquares.product e⟩
  have hc : (p 0).product = κ (g pin.c) ^ 2 :=
    hinj (by rw [map_pow, jκ, (gens 0).2.2, gen_mer₀])
  have hC : (p 1).product = κ (g pin.C) ^ 2 :=
    hinj (by rw [map_pow, jκ, (gens 1).2.2, gen_mer₁])
  have mix (i) : ((p i).mixed (κ (2⁻¹))) ^ 2 = (p i).left * (p i).right * (p i).product := by
    apply hinj
    rw [map_pow, ← mixed_map, pgen, jκ, ofPair_eq_ofTraces, mixed_ofTraces _ _ _ _ hhalf,
      map_mul, map_mul, (gens i).1, (gens i).2.1, (gens i).2.2]
    ring
  have hx : ((p 0).externalTrace (κ (2⁻¹)) (κ (g pin.h))) ^ 2 = (p 0).left ∧
      (p 0).left = (p 2).right := by
    exact ⟨hinj (by rw [map_pow, gen_ext₀, (gens 0).1]; exact hm.p0.2.2.trans hm.p0.1.symm),
      hinj (by rw [(gens 0).1, (gens 2).2.1]; exact hm.p0.1.trans hm.p0.2.1.symm)⟩
  have hy : ((p 1).externalTrace (κ (2⁻¹)) (κ (g pin.H'))) ^ 2 = (p 0).right := by
    apply hinj
    rw [map_pow, gen_ext₁, (gens 0).2.1]
    exact hm.p1.2.trans hm.p1.1.symm
  have hY : ((p 2).externalTrace (κ (2⁻¹)) 1) ^ 2 = (p 1).right := by
    apply hinj
    rw [map_pow, gen_ext₂, (gens 1).2.1]
    exact hm.p3.2.trans hm.p3.1.symm
  have hX : (p 1).left = (p 2).left := by
    apply hinj
    rw [(gens 1).1, (gens 2).1]
    exact hm.p2.1.trans hm.p2.2.symm
  let d₀ := tr (pin.ρ 2 (B.selfA 2 * B.selfB 2))
  have ep₀ : (p 0).map ev = ofTraces (g pin.x) (g pin.y) (g pin.c) := by
    rw [ppin]
    simp only [tr, pin.matched.p0.1, pin.matched.p1.1, pin.tr_c]
    rfl
  have ep₁ : (p 1).map ev = ofTraces (g pin.X) (g pin.Y) (g pin.C) := by
    rw [ppin]
    simp only [tr, pin.matched.p2.1, pin.matched.p3.1, pin.tr_C]
    rfl
  have ep₂ : (p 2).map ev = ofTraces (g pin.X) (g pin.x) (g d₀) := by
    rw [ppin]
    simp only [tr, pin.matched.p2.2, pin.matched.p0.2.1]
    rfl
  obtain ⟨e₀, e₁, e₂⟩ := pin_external_equations pin handle_ext
  have epin₀ := congrArg g e₀
  have epin₁ := congrArg g e₁
  have epin₂ := congrArg g e₂
  simp only [map_pow, map_mul, map_sub, map_add, map_ofNat] at epin₀ epin₁ epin₂
  have enz : g pin.x ≠ 0 ∧ g pin.y ≠ 0 ∧ g pin.X ≠ 0 ∧ g pin.Y ≠ 0 ∧ g pin.c ≠ 0 ∧ g pin.C ≠ 0 := by
    simpa only [map_ne_zero] using hnz
  obtain ⟨x, y, X, Y, d, hs, ⟨ex, ey, eX, eY, ed⟩, ⟨xs, ys, Xs, Ys, ds⟩⟩ :=
    exists_signed_matching p ep₀ ep₁ ep₂ epin₀ epin₁
      (by simpa only [← map_mul (pin.ρ 2)] using epin₂) enz hc hC mix hx hy hY hX
  change g pin.c = f (Certificate.tr q) ∧ g pin.C = f (Certificate.tr Q) ∧
    g pin.h = f h ∧ g pin.H' = f H' at hdata
  obtain ⟨ec, eC, eh, eH⟩ := hdata
  rw [ec, eh, eC, eH] at hs
  have hq₁ := sq_ne_one_of_map_trace f ec (by simpa only [← map_pow, ← map_ofNat g,
    ne_eq, g.injective.eq_iff] using pin.generic.1)
  have hQ₁ := sq_ne_one_of_map_trace f eC (by simpa only [← map_pow, ← map_ofNat g,
    ne_eq, g.injective.eq_iff] using pin.generic.2.2.1)
  have hh : h ≠ 0 := fun e ↦ (map_ne_zero g).mpr pin.generic.2.1 (by rw [eh, e, map_zero])
  have hH : H' ≠ 0 := fun e ↦ (map_ne_zero g).mpr pin.generic.2.2.2 (by rw [eH, e, map_zero])
  obtain ⟨x', y', X', Y', d', tx, ty, tX, tY, td⟩ := IsMatched.constant_of_generic_pin hq hq₁ hQ hQ₁
    hh hH hdeg hs (by simpa only [ex, ey, eX, eY] using hgeneric)
  have lift_sq {v : A} {u : E} {c : L} (hv : (v : RatFunc L) = RatFunc.C c)
      (hu : j (v ^ 2) = u ^ 2) : ∃ b : L, σ b = u ^ 2 := by
    refine ⟨c ^ 2, ?_⟩
    have ev : j (v ^ 2) = I ((v : RatFunc L) ^ 2) := rfl
    rw [← hu, ev, hv, ← map_pow]
    rfl
  refine external_family_constant_of_trace_triples P handle_gen ρ r t hρ hfixed hm ?_
  dsimp only
  intro i
  fin_cases i
  · exact ⟨lift_sq tx ((congrArg j xs).trans (gens 0).1),
      lift_sq ty ((congrArg j ys).trans (gens 0).2.1),
      g pin.c ^ 2, (map_pow σ _ _).trans gen_mer₀.symm⟩
  · exact ⟨lift_sq tX ((congrArg j Xs).trans (gens 1).1),
      lift_sq tY ((congrArg j Ys).trans (gens 1).2.1),
      g pin.C ^ 2, (map_pow σ _ _).trans gen_mer₁.symm⟩
  · exact ⟨lift_sq tX ((congrArg j (Xs.trans hX)).trans (gens 2).1),
      lift_sq tx ((congrArg j (xs.trans hx.2)).trans (gens 2).2.1),
      lift_sq td ((congrArg j ds).trans (gens 2).2.2)⟩

end ExoticS4.Characters.MatchedPoint
