module

public import ExoticS4.Spikes.S3CyclicStrip
public import ExoticS4.Lib.Strict.DotAlgebra

/-!
# The closed coefficient in the four-foot special fibre

F l.1196–1232, 2564–2574, 2590–2595. On the diagonal of the reduced arc
category take the coefficient of the dot on each circle. In the integral
arc realization the two reversed products have the same coloring
function. This proves cyclicity on all arrows after reduction.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.S3CyclicStrip

open CategoryTheory Gl2 Gl2.Annular AnnularSaddles Strict Strict.Trace

set_option backward.isDefEq.respectTransparency false

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {pigments : Pigments R} (hT : Transcendental k pigments.teeVal)

section Arc

variable {O : Type} [Fintype O]

open Classical in
/-- Coefficient of the fully dotted basis vector on a matching diagonal
at `T = 0` (F l.1196–1232). -/
def topCoeff (a : Arc pigments k O) :
    ((Arc₀.reduce pigments k O).obj a ⟶ (Arc₀.reduce pigments k O).obj a) →ₗ[k] k :=
  (Arc₀.dotted₀Basis hT a a).coord Finset.univ

open Classical in
private theorem topCoeff_dotted (a : Arc pigments k O) (S : Finset _) :
    topCoeff hT a (Arc₀.dotted₀ hT a a S) = if S = Finset.univ then 1 else 0 := by
  have h : (Arc₀.dotted₀Basis hT a a) S = Arc₀.dotted₀ hT a a S :=
    Module.Basis.mk_apply _ _ _
  rw [← h]
  simp [topCoeff, Module.Basis.coord_apply, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

open Classical in
private theorem topCoeff_reduce (a : Arc pigments k O) (f : a ⟶ a) :
    topCoeff hT a (Arc₀.reduceHom a a f) =
      (Arc₀.homBasis hT a a).coord (0, Finset.univ) f := by
  suffices topCoeff hT a ∘ₗ Arc₀.reduceHom a a = (Arc₀.homBasis hT a a).coord (0, Finset.univ) by
    exact LinearMap.congr_fun this f
  apply (Arc₀.homBasis hT a a).ext
  rintro ⟨n, S⟩
  cases n with
  | zero =>
    change topCoeff hT a (Arc₀.dotted₀ hT a a S) = _
    simp [topCoeff_dotted, Module.Basis.coord_apply, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  | succ n =>
    rw [LinearMap.comp_apply, ← Arc₀.teeMul_homBasis hT a a (n, S),
      Arc₀.reduceHom_teeMul, map_zero, Arc₀.coord_teeMul]

open Classical in
private theorem topCoord_congr {π τ : Equiv.Perm O} (h : π = τ)
    (x : pigments.homSub k π) (y : pigments.homSub k τ) (he : x.val = y.val) :
    (pigments.homBasis hT π).coord (0, Finset.univ) x =
      (pigments.homBasis hT τ).coord (0, Finset.univ) y := by
  subst τ
  exact congrArg ((pigments.homBasis hT π).coord (0, Finset.univ)) (Subtype.ext he)

/-- The top coefficient is cyclic on every mixed or diagonal pair of reduced
matching arrows (F l.1217–1232). -/
theorem topCoeff_cyclic (a b : Arc pigments k O)
    (f : (Arc₀.reduce pigments k O).obj a ⟶ (Arc₀.reduce pigments k O).obj b)
    (g : (Arc₀.reduce pigments k O).obj b ⟶ (Arc₀.reduce pigments k O).obj a) :
    topCoeff hT a (f ≫ g) = topCoeff hT b (g ≫ f) := by
  obtain ⟨f, rfl⟩ := Arc₀.map_surjective f
  obtain ⟨g, rfl⟩ := Arc₀.map_surjective g
  rw [← Functor.map_comp, ← Functor.map_comp]
  change topCoeff hT a (Arc₀.reduceHom a a (f ≫ g)) =
    topCoeff hT b (Arc₀.reduceHom b b (g ≫ f))
  rw [topCoeff_reduce, topCoeff_reduce]
  exact topCoord_congr hT (by simp) _ _ (by rw [Arc.comp_val, Arc.comp_val, mul_comm f.val g.val])

open Classical in
private theorem topCoeff_homDeg (a : Arc pigments k O) {q : ℤ}
    (hq : q ≠ 2 * (Fintype.card O : ℤ))
    {f : (Arc₀.reduce pigments k O).obj a ⟶ (Arc₀.reduce pigments k O).obj a}
    (hf : f ∈ Arc₀.homDeg hT a a q) : topCoeff hT a f = 0 := by
  have hc : Arc₀.degree a a Finset.univ = 2 * (Fintype.card O : ℤ) := by
    have hinj : Function.Injective (Quotient.mk
        (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm))) := by
      intro x y h
      obtain ⟨n, hn⟩ := Quotient.exact h
      simpa only [inv_mul_cancel, one_zpow, Equiv.Perm.one_apply] using hn
    have hcard : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm))) =
        Fintype.card O :=
      (Fintype.card_congr (Equiv.ofBijective _ ⟨hinj, Quotient.mk_surjective⟩)).symm
    simp only [Arc₀.degree, Arc₀.circles, Finset.card_univ, hcard, sub_self, zero_add]
  have hle : Arc₀.homDeg hT a a q ≤ LinearMap.ker (topCoeff hT a) := by
    rw [Arc₀.homDeg_eq_span_image, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    have hS' : S ≠ Finset.univ := fun e =>
      hq ((e ▸ hS : Arc₀.degree a a Finset.univ = q).symm.trans hc)
    exact LinearMap.mem_ker.mpr (by simp [topCoeff_dotted, hS'])
  exact LinearMap.mem_ker.mp (hle hf)

end Arc

/-- Cyclic evaluation of the closed, fully dotted disk coefficient on the
entire normalized matching trace, including all bar lengths (F l.2590–2595). -/
def diskTop {m : ℕ} (r : Matching m) :
    BalancedEval (Bimodule.diagonal (matchingDisk hT r))
      ((GComplex.ofModule (k := k) k).qshift (2 * (Fintype.card (Matching.Evens m) : ℤ))) where
  app a :=
    { f := topCoeff hT (Matching.toArc pigments k r a)
      comm := by
        change topCoeff hT (Matching.toArc pigments k r a) ∘ₗ 0 = 0 ∘ₗ _
        rw [LinearMap.comp_zero, LinearMap.zero_comp]
      deg_le := by
        intro i q f hf
        let A := Matching.toArc pigments k r a
        change f ∈ (Arc₀.homComplex hT A A).deg i q at hf
        change topCoeff hT A f ∈ ((GComplex.ofModule (k := k) k).qshift
          (2 * (Fintype.card (Matching.Evens m) : ℤ))).deg i q
        by_cases hi : i = 0
        · subst i
          by_cases hq : q = 2 * (Fintype.card (Matching.Evens m) : ℤ)
          · subst q
            change _ ∈ (GComplex.ofModule (k := k) k).deg 0 (_ - _)
            rw [sub_self]
            exact GComplex.mem_ofModule_deg_zero k _
          · rw [topCoeff_homDeg hT _ hq (by simpa [Arc₀.homComplex] using hf)]
            exact zero_mem _
        · have hz : f = 0 := by
            simpa [Arc₀.homComplex, hi] using hf
          rw [hz, map_zero]
          exact zero_mem _ }
  balance := by
    intro a b i q j r' f x hf hx
    by_cases hi : i = 0
    · subst i
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
      exact topCoeff_cyclic hT (Matching.toArc pigments k r a)
        (Matching.toArc pigments k r b) x f
    · change f ∈ (Arc₀.homComplex hT
        (Matching.toArc pigments k r b) (Matching.toArc pigments k r a)).deg i q at hf
      have hz : f = 0 := by simpa [Arc₀.homComplex, hi] using hf
      change topCoeff hT _ ((matchingDisk hT r).compL a b a f x) =
        _ • topCoeff hT _ ((matchingDisk hT r).compL b a b x f)
      rw [hz]
      simp [LinearMap.zero_apply]

/-- The top functional takes value one on the actual reduced two-dot foam
at either marked matching (F l.1196–1232, 2564–2574). -/
theorem diskTop_topLetter (s : Bool) :
    (diskTop hT adjacent).chainMap.f
      (insertZero (Bimodule.diagonal (matchingDisk hT adjacent)) (side s)
        (topLetter pigments hT s).val) = (1 : k) := by
  classical
  change (diskTop hT adjacent).evalLinear
    (insertZero (Bimodule.diagonal (matchingDisk hT adjacent)) (side s)
      (topLetter pigments hT s).val) = (1 : k)
  rw [BalancedEval.evalLinear_insertZero]
  change topCoeff hT (Matching.toArc pigments k adjacent (side s))
    (topLetter pigments hT s).val = 1
  simp only [topLetter_val pigments hT s, topCoeff_dotted, ite_true]

/-- All three reductions of the actual closed disk word have detector value
one (F l.2564–2574, 2590–2595). -/
theorem diskTop_threeCuts :
    let S := flatSlide pigments hT
    let s := saddle pigments hT
    let g := capDot pigments hT
    let t := reverseSaddle pigments hT
    let E := (diskTop hT adjacent).chainMap
    E.f (beforeSaddle S s g t) = (1 : k) ∧
      E.f (beforeDot S s g t) = (1 : k) ∧ E.f (beforeReturn S s g t) = (1 : k) := by
  dsimp only
  let E := (diskTop hT adjacent).chainMap
  have hz (x : (complex (Bimodule.diagonal (matchingDisk hT adjacent))).V) :
      E.f ((complex (Bimodule.diagonal (matchingDisk hT adjacent))).d x) = 0 :=
    (E.comm_apply x).trans (LinearMap.zero_apply _)
  have hI : E.f (beforeSaddle (flatSlide pigments hT) (saddle pigments hT) (capDot pigments hT)
      (reverseSaddle pigments hT)) = (1 : k) := by
    rw [flat_beforeSaddle]
    exact diskTop_topLetter hT false
  have h₁ := congrArg E.f (saddle_boundary (flatSlide pigments hT) (saddle pigments hT)
    (capDot pigments hT) (reverseSaddle pigments hT) (flatPassage pigments hT (saddle pigments hT)))
  have h₂ := congrArg E.f (dot_boundary (flatSlide pigments hT) (saddle pigments hT)
    (capDot pigments hT) (reverseSaddle pigments hT) (flatPassage pigments hT (capDot pigments hT)))
  rw [hz, map_sub] at h₁ h₂
  exact ⟨hI, (sub_eq_zero.mp h₁.symm).trans hI,
    (sub_eq_zero.mp h₂.symm).trans ((sub_eq_zero.mp h₁.symm).trans hI)⟩

/-- Read one basis coefficient of a flat matching Hom, with its actual
quantum degree (F l.1196–1232). -/
def arcCoord {O : Type} [Fintype O] (a : Arc pigments k O)
    (U : Finset (Quotient (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))) :
    GComplex.Hom (Arc₀.homComplex hT a a)
      ((GComplex.ofModule (k := k) k).qshift (Arc₀.degree a a U)) where
  f := (Arc₀.dotted₀Basis hT a a).coord U
  comm := by
    change _ ∘ₗ 0 = 0 ∘ₗ _
    rw [LinearMap.comp_zero, LinearMap.zero_comp]
  deg_le := by
    classical
    intro i q f hf
    change (Arc₀.dotted₀Basis hT a a).coord U f ∈
      (GComplex.ofModule (k := k) k).deg i (q - Arc₀.degree a a U)
    by_cases hi : i = 0
    · subst i
      by_cases hq : q = Arc₀.degree a a U
      · subst q
        simpa only [sub_self] using
          GComplex.mem_ofModule_deg_zero k ((Arc₀.dotted₀Basis hT a a).coord U f)
      · have hle : Arc₀.homDeg hT a a q ≤
            LinearMap.ker ((Arc₀.dotted₀Basis hT a a).coord U) := by
          rw [Arc₀.homDeg_eq_span_image, Submodule.span_le]
          rintro _ ⟨V, hV, rfl⟩
          have hne : V ≠ U := fun e => hq ((e ▸ hV : Arc₀.degree a a U = q).symm)
          change (Arc₀.dotted₀Basis hT a a).coord U (Arc₀.dotted₀ hT a a V) = 0
          rw [← show (Arc₀.dotted₀Basis hT a a) V = Arc₀.dotted₀ hT a a V
            from Module.Basis.mk_apply _ _ _]
          simp [Module.Basis.coord_apply, hne]
        have hf' : f ∈ Arc₀.homDeg hT a a q := by simpa [Arc₀.homComplex] using hf
        rw [LinearMap.mem_ker.mp (hle hf')]
        exact zero_mem _
    · have hz : f = 0 := by simpa [Arc₀.homComplex, hi] using hf
      rw [hz, map_zero]
      exact zero_mem _

@[simp] theorem arcCoord_dotted {O : Type} [Fintype O] (a : Arc pigments k O)
    (U : Finset (Quotient (Equiv.Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))) :
    (arcCoord hT a U).f (Arc₀.dotted₀ hT a a U) = (1 : k) := by
  classical
  change (Arc₀.dotted₀Basis hT a a).coord U (Arc₀.dotted₀ hT a a U) = _
  rw [← show (Arc₀.dotted₀Basis hT a a) U = Arc₀.dotted₀ hT a a U
    from Module.Basis.mk_apply _ _ _]
  simp [Module.Basis.coord_apply]

open Classical in
/-- In the split flat model take the disk top coefficient, the constant
coefficient on the old arcs, and the single-dot coefficient on the spectator
(F l.1196–1232, 2564–2574). -/
def splitDetector (a : Arc pigments k (Matching.Evens 2)) :=
  (diskTop hT adjacent).chainMap.tensorMap
    ((arcCoord hT a ∅).tensorMap (arcCoord hT a {Quotient.mk _ p₀}))

open TensorProduct in
open Classical in
/-- The dotted spectator survives the detector together with both old arcs and
the disk coefficient. The value is a tensor of the three scalar ones
(F l.1196–1232, 2564–2574). -/
theorem splitDetector_dotted (a : Arc pigments k (Matching.Evens 2)) (s : Bool) :
    (splitDetector hT a).f
      (insertZero (Bimodule.diagonal (matchingDisk hT adjacent)) (side s)
        (topLetter pigments hT s).val ⊗ₜ[k]
        (Arc₀.dotted₀ hT a a ∅ ⊗ₜ[k] Arc₀.dotted₀ hT a a {Quotient.mk _ p₀})) =
      (1 : k) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) := by
  change (diskTop hT adjacent).chainMap.f _ ⊗ₜ[k]
    ((arcCoord hT a ∅).f _ ⊗ₜ[k] (arcCoord hT a {Quotient.mk _ p₀}).f _) = _
  rw [diskTop_topLetter, arcCoord_dotted, arcCoord_dotted]

open TensorProduct in
open Classical in
/-- Leaving the spectator undotted gives zero with the same marked cap
(F l.1196–1232, 2564–2574). -/
theorem splitDetector_undotted (a : Arc pigments k (Matching.Evens 2)) (s : Bool) :
    (splitDetector hT a).f
      (insertZero (Bimodule.diagonal (matchingDisk hT adjacent)) (side s)
        (topLetter pigments hT s).val ⊗ₜ[k]
        (Arc₀.dotted₀ hT a a ∅ ⊗ₜ[k] Arc₀.dotted₀ hT a a ∅)) = 0 := by
  have h : (arcCoord hT a {Quotient.mk _ p₀}).f (Arc₀.dotted₀ hT a a ∅) = 0 := by
    change (Arc₀.dotted₀Basis hT a a).coord {Quotient.mk _ p₀} (Arc₀.dotted₀ hT a a ∅) = 0
    rw [← show (Arc₀.dotted₀Basis hT a a) ∅ = Arc₀.dotted₀ hT a a ∅
      from Module.Basis.mk_apply _ _ _]
    simp [Module.Basis.coord_apply]
  change (diskTop hT adjacent).chainMap.f _ ⊗ₜ[k]
    ((arcCoord hT a ∅).f (Arc₀.dotted₀ hT a a ∅) ⊗ₜ[k]
      (arcCoord hT a {Quotient.mk _ p₀}).f (Arc₀.dotted₀ hT a a ∅)) = _
  rw [h, tmul_zero, tmul_zero]

open TensorProduct in
open Classical in
/-- The split dotted coefficient survives incoming boundaries in every bar length
(F l.2564–2574, 2590–2595). -/
theorem splitDotted_not_boundary [Nontrivial k] (a : Arc pigments k (Matching.Evens 2)) (s : Bool) :
    let A := (Arc₀.homComplex hT a a).tensor (Arc₀.homComplex hT a a)
    let B := (complex (Bimodule.diagonal (matchingDisk hT adjacent))).tensor A
    ¬ ∃ x : B.V, B.d x =
      insertZero (Bimodule.diagonal (matchingDisk hT adjacent)) (side s)
        (topLetter pigments hT s).val ⊗ₜ[k]
        (Arc₀.dotted₀ hT a a ∅ ⊗ₜ[k] Arc₀.dotted₀ hT a a {Quotient.mk _ p₀}) := by
  dsimp only
  rintro ⟨x, hx⟩
  have he := (splitDetector hT a).comm_apply x
  rw [hx, splitDetector_dotted] at he
  change (1 : k) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) =
    (((GComplex.ofModule (k := k) k).qshift (2 * (Fintype.card (Matching.Evens 2) : ℤ))).tensor
      (((GComplex.ofModule (k := k) k).qshift (Arc₀.degree a a ∅)).tensor
        ((GComplex.ofModule (k := k) k).qshift (Arc₀.degree a a {Quotient.mk _ p₀})))).d
      ((splitDetector hT a).f x) at he
  simp only [GComplex.tensor, GComplex.ofModule, GComplex.qshift, map_zero_left, map_zero_right,
    add_zero, LinearMap.zero_apply] at he
  have h₁ := congrArg (TensorProduct.lid k (k ⊗[k] k)) he
  have h₂ := congrArg (TensorProduct.lid k k) h₁
  simp at h₂

end ExoticS4.Spikes.S3CyclicStrip
