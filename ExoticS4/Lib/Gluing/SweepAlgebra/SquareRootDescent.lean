module

public import ExoticS4.Lib.Gluing.SweepAlgebra.VertexRealization
public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.Character.Charpoly.Basic
public import TauCeti.RepresentationTheory.Character.Twist

/-!
# Square-root normalization, paired-trace lifting, and deck-zero descent

Algebraic formalization of F l.3095–3112 for rank-two sweep traces:

1. **Square-root normalization**: from an arbitrary `RankTwoTrace Γ R` (with `2` invertible),
   the determinant `detHom : Γ →* Rˣ` is multiplicative, character twists `T.twist α` preserve
   the rank-two trace axioms and paired traces `P_g = T.trace g * T.trace g⁻¹`, and a square-root
   character `α` with `α g ^ 2 = (T.detHom g)⁻¹` normalizes `T` to `twiceDet = 2` (`det = 1`)
   whose squared traces equal the original paired traces. Such `α` always exists on a free group
   over an algebraically closed field and on the canonical central double cover `detRootCover`.
2. **Paired-trace and square-algebra lifting**: the full trace algebra is integral over
   `squareAlgebra`, `pairProductAlgebra`, and (when `twiceDet = 2`) `pairedAlgebra`. Every
   algebraically closed characteristic-zero field point lifts to a point of the full trace algebra
   preserving all pin denominators and to a semisimple `SL₂` representation.
3. **Uniqueness up to central sign twist and `PGL₂` invariance**: two `SL₂(k)` representations
   with equal squared traces have identical triple products, commutator traces, and adjoint
   (`PGL₂`) characters, and differ up to semisimplification by a central sign twist
   `ε : Γ →* {±1}`, which is unique whenever nonzero traces generate `Γ`.
4. **Descent to deck-displacement zero**: for a deck-displacement homomorphism `δ : Γ →* M`,
   the degree-zero trace subalgebra `deckZeroSubalgebra` contains `pairedAlgebra` and all `ker δ`
   traces, is invariant under all deck twists, lifts field points to `SL₂(k)` representations whose
   `PGL₂` character, `ker δ` character, and pin denominators depend only on the degree-zero point,
   and commutes with localization at nonvanishing degree-zero denominators.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra

open Matrix

/-! ### Part 1: Determinant homomorphism, character twists, and square-root normalization -/

namespace RankTwoTrace

section TwistAndPaired

variable {Γ R : Type*} [Group Γ] [CommRing R]

/-- The paired trace `P_g = T(g) T(g⁻¹)` of a rank-two trace (F l.2618–2619). -/
def pairedTrace (T : RankTwoTrace Γ R) (g : Γ) : R :=
  T.trace g * T.trace g⁻¹

/-- Twist a rank-two trace by a multiplicative character `α : Γ →* R`. -/
def twist (T : RankTwoTrace Γ R) (α : Γ →* R) : RankTwoTrace Γ R where
  trace g := α g * T.trace g
  one := by rw [map_one, one_mul, T.one]
  cyclic a b := by rw [map_mul, map_mul, mul_comm (α a) (α b), T.cyclic]
  polarized a b c := by
    have h := T.polarized a b c
    simp only [map_mul]
    linear_combination α a * α b * α c * h

@[simp]
theorem twist_trace (T : RankTwoTrace Γ R) (α : Γ →* R) (g : Γ) :
    (T.twist α).trace g = α g * T.trace g := rfl

theorem twist_twiceDet (T : RankTwoTrace Γ R) (α : Γ →* R) (g : Γ) :
    (T.twist α).twiceDet g = α g ^ 2 * T.twiceDet g := by
  simp only [twiceDet, twist_trace, map_mul]
  ring

theorem twist_one (T : RankTwoTrace Γ R) : T.twist 1 = T := by
  cases T
  simp [twist]

theorem twist_twist (T : RankTwoTrace Γ R) (α β : Γ →* R) :
    (T.twist α).twist β = T.twist (β * α) := by
  cases T
  simp [twist, mul_assoc]

/-- Twisting by a unit character `α : Γ →* Rˣ` leaves all paired traces unchanged. -/
theorem twist_pairedTrace (T : RankTwoTrace Γ R) (α : Γ →* Rˣ) (g : Γ) :
    (T.twist ((Units.coeHom R).comp α)).pairedTrace g = T.pairedTrace g := by
  simp only [pairedTrace, twist_trace, MonoidHom.comp_apply, Units.coeHom_apply]
  have hinv : (α g : R) * (α g⁻¹ : R) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  calc (α g : R) * T.trace g * ((α g⁻¹ : R) * T.trace g⁻¹)
      = ((α g : R) * (α g⁻¹ : R)) * (T.trace g * T.trace g⁻¹) := by ring
    _ = T.trace g * T.trace g⁻¹ := by rw [hinv, one_mul]

/-- Pull back a rank-two trace along a group homomorphism. -/
def comap {Γ' : Type*} [Group Γ'] (T : RankTwoTrace Γ R) (f : Γ' →* Γ) : RankTwoTrace Γ' R where
  trace g := T.trace (f g)
  one := by rw [map_one, T.one]
  cyclic a b := by rw [map_mul, map_mul, T.cyclic]
  polarized a b c := by simpa only [map_mul] using T.polarized (f a) (f b) (f c)

@[simp]
theorem comap_trace {Γ' : Type*} [Group Γ'] (T : RankTwoTrace Γ R) (f : Γ' →* Γ) (g : Γ') :
    (T.comap f).trace g = T.trace (f g) := rfl

theorem comap_twiceDet {Γ' : Type*} [Group Γ'] (T : RankTwoTrace Γ R) (f : Γ' →* Γ) (g : Γ') :
    (T.comap f).twiceDet g = T.twiceDet (f g) := by
  simp only [twiceDet, comap_trace, map_mul]

/-- When `twiceDet g = 2` and `2` is regular in `R`, `T.trace g⁻¹ = T.trace g`. -/
theorem trace_inv_of_twiceDet_eq_two (T : RankTwoTrace Γ R)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2) (g : Γ) :
    T.trace g⁻¹ = T.trace g := by
  have h := T.recurrence_twice g⁻¹ g
  simp only [inv_mul_cancel, one_mul, T.one, hdet g] at h
  have h0 : 2 * (T.trace g⁻¹ - T.trace g) = 0 := by linear_combination h
  exact sub_eq_zero.mp (h2 _ h0)

/-- When `twiceDet g = 2` and `2` is regular in `R`, paired traces equal squared traces. -/
theorem pairedTrace_eq_sq (T : RankTwoTrace Γ R)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2) (g : Γ) :
    T.pairedTrace g = T.trace g ^ 2 := by
  rw [pairedTrace, T.trace_inv_of_twiceDet_eq_two h2 hdet g, sq]

/-- Determinant-one trace recurrence in the form `t(gh) + t(gh⁻¹) = t(g) t(h)`. -/
theorem trace_mul_add_trace_mul_inv (T : RankTwoTrace Γ R)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2) (g h : Γ) :
    T.trace (g * h) + T.trace (g * h⁻¹) = T.trace g * T.trace h := by
  have hr := T.recurrence_twice (g * h⁻¹) h
  simp only [mul_assoc, inv_mul_cancel, mul_one, hdet h] at hr
  have h0 : 2 * (T.trace (g * h) + T.trace (g * h⁻¹) - T.trace g * T.trace h) = 0 := by
    linear_combination hr
  exact sub_eq_zero.mp (h2 _ h0)

section TwoInvertible

variable [Invertible (2 : R)]

/-- The determinant character `detHom : Γ →* Rˣ` of a rank-two trace (F l.2615–2618). -/
def detHom (T : RankTwoTrace Γ R) : Γ →* Rˣ where
  toFun g := ⟨T.det g, T.det g⁻¹, T.det_mul_inv g, by rw [mul_comm, T.det_mul_inv]⟩
  map_one' := Units.ext T.det_one
  map_mul' a b := Units.ext (T.det_mul a b)

@[simp]
theorem detHom_val (T : RankTwoTrace Γ R) (g : Γ) : (T.detHom g : R) = T.det g := rfl

theorem twist_det (T : RankTwoTrace Γ R) (α : Γ →* R) (g : Γ) :
    (T.twist α).det g = α g ^ 2 * T.det g := by
  simp only [det, twist_twiceDet]
  ring

/-- Square-root normalization of a rank-two trace by a character `α : Γ →* Rˣ`. -/
def normalize (T : RankTwoTrace Γ R) (α : Γ →* Rˣ) : RankTwoTrace Γ R :=
  T.twist ((Units.coeHom R).comp α)

omit [Invertible (2 : R)] in
@[simp]
theorem normalize_trace (T : RankTwoTrace Γ R) (α : Γ →* Rˣ) (g : Γ) :
    (T.normalize α).trace g = (α g : R) * T.trace g := rfl

/-- Twisting by a square root `α` of `detHom⁻¹` normalizes the determinant to `1`. -/
theorem normalize_det (T : RankTwoTrace Γ R) (α : Γ →* Rˣ)
    (hα : ∀ g, α g ^ 2 = (T.detHom g)⁻¹) (g : Γ) :
    (T.normalize α).det g = 1 := by
  rw [normalize, twist_det]
  change (α g : R) ^ 2 * (T.detHom g : R) = 1
  rw [← Units.val_pow_eq_pow_val, hα g, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Twisting by a square root `α` of `detHom⁻¹` gives `twiceDet = 2`. -/
theorem normalize_twiceDet (T : RankTwoTrace Γ R) (α : Γ →* Rˣ)
    (hα : ∀ g, α g ^ 2 = (T.detHom g)⁻¹) (g : Γ) :
    (T.normalize α).twiceDet g = 2 := by
  rw [← (T.normalize α).two_mul_det g, T.normalize_det α hα g, mul_one]

/-- The squared normalized trace equals the original paired trace `P_g = T(g) T(g⁻¹)`. -/
theorem normalize_trace_sq (T : RankTwoTrace Γ R) (α : Γ →* Rˣ)
    (hα : ∀ g, α g ^ 2 = (T.detHom g)⁻¹) (g : Γ) :
    (T.normalize α).trace g ^ 2 = T.pairedTrace g := by
  have h2 : ∀ x : R, 2 * x = 0 → x = 0 := fun x hx =>
    (isUnit_of_invertible (2 : R)).mul_left_cancel (hx.trans (mul_zero 2).symm)
  rw [← (T.normalize α).pairedTrace_eq_sq h2 (T.normalize_twiceDet α hα) g]
  exact T.twist_pairedTrace α g

end TwoInvertible

end TwistAndPaired

section FieldNormalization

variable {Γ k : Type*} [Group Γ] [Field k] [CharZero k]

/-- Over a field of characteristic zero, `T.twiceDet g / 2` is automatically nonzero. -/
theorem div_two_twiceDet_ne_zero (T : RankTwoTrace Γ k) (g : Γ) :
    (T.trace g ^ 2 - T.trace (g * g)) / 2 ≠ 0 := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  have h : (T.trace g ^ 2 - T.trace (g * g)) / 2 = T.det g := by
    rw [det, twiceDet, invOf_eq_inv, div_eq_inv_mul]
  rw [h]
  exact (T.det_isUnit g).ne_zero

/-- The determinant character `Γ →* kˣ` over a characteristic-zero field, with value
`(T.trace g ^ 2 - T.trace (g * g)) / 2`. -/
noncomputable def detFieldHom (T : RankTwoTrace Γ k) : Γ →* kˣ :=
  letI : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  T.detHom

theorem detFieldHom_val (T : RankTwoTrace Γ k) (g : Γ) :
    (T.detFieldHom g : k) = (T.trace g ^ 2 - T.trace (g * g)) / 2 := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  change T.det g = _
  rw [det, twiceDet, invOf_eq_inv, div_eq_inv_mul]

omit [CharZero k] in
/-- Over an algebraically closed field, every character `d : FreeGroup S →* kˣ` admits a
square-root character `α : FreeGroup S →* kˣ` with `α g ^ 2 = (d g)⁻¹`. -/
theorem exists_sqrt_hom_freeGroup [IsAlgClosed k] {S : Type*}
    (d : FreeGroup S →* kˣ) :
    ∃ α : FreeGroup S →* kˣ, ∀ g, α g ^ 2 = (d g)⁻¹ := by
  have hex : ∀ s : S, ∃ u : kˣ, u ^ 2 = (d (FreeGroup.of s))⁻¹ := by
    intro s
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (((d (FreeGroup.of s))⁻¹ : kˣ) : k)
      (by decide : 0 < 2)
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hr
      exact Units.ne_zero ((d (FreeGroup.of s))⁻¹) hr.symm
    exact ⟨Units.mk0 r hr0, Units.ext (by simpa [pow_two] using hr)⟩
  choose u hu using hex
  let α : FreeGroup S →* kˣ := FreeGroup.lift u
  refine ⟨α, fun g => ?_⟩
  let invHom : kˣ →* kˣ :=
    { toFun := fun x => x⁻¹
      map_one' := inv_one
      map_mul' := fun a b => by rw [_root_.mul_inv_rev, mul_comm] }
  have heq : (powMonoidHom (α := kˣ) 2).comp α = invHom.comp d := by
    apply FreeGroup.ext_hom
    intro s
    simpa [α, invHom] using hu s
  exact DFunLike.congr_fun heq g

/-- Every rank-two trace on a free group over an algebraically closed field of characteristic zero
admits a square-root normalization to `det = 1` whose squared traces equal the paired traces. -/
theorem exists_normalize_freeGroup [IsAlgClosed k] {S : Type*}
    (T : RankTwoTrace (FreeGroup S) k) :
    ∃ α : FreeGroup S →* kˣ,
      let T' := T.twist ((Units.coeHom k).comp α)
      (∀ g, T'.twiceDet g = 2) ∧ (∀ g, T'.trace g ^ 2 = T.pairedTrace g) := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  obtain ⟨α, hα⟩ := exists_sqrt_hom_freeGroup T.detHom
  exact ⟨α, T.normalize_twiceDet α hα, T.normalize_trace_sq α hα⟩

/-- The canonical central double cover `{(g, u) : Γ × kˣ | u^2 = (det g)⁻¹}` on which the
square-root normalization character always exists for an arbitrary group `Γ`. -/
noncomputable def detRootCover (T : RankTwoTrace Γ k) : Subgroup (Γ × kˣ) where
  carrier := {p | p.snd ^ 2 = (T.detFieldHom p.fst)⁻¹}
  mul_mem' {a b} ha hb := by
    change (a.snd * b.snd) ^ 2 = (T.detFieldHom (a.fst * b.fst))⁻¹
    rw [mul_pow, ha, hb, map_mul, _root_.mul_inv_rev, mul_comm]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change a.snd⁻¹ ^ 2 = (T.detFieldHom a.fst⁻¹)⁻¹
    rw [inv_pow, ha, map_inv, inv_inv]

/-- Projection from the square-root double cover to `Γ`. -/
noncomputable def detRootCoverProj (T : RankTwoTrace Γ k) : T.detRootCover →* Γ :=
  (MonoidHom.fst Γ kˣ).comp T.detRootCover.subtype

/-- The tautological square-root character on `T.detRootCover`. -/
noncomputable def detRootCoverChar (T : RankTwoTrace Γ k) : T.detRootCover →* kˣ :=
  (MonoidHom.snd Γ kˣ).comp T.detRootCover.subtype

/-- Over an algebraically closed field, `detRootCoverProj` is surjective. -/
theorem detRootCoverProj_surjective [IsAlgClosed k] (T : RankTwoTrace Γ k) :
    Function.Surjective T.detRootCoverProj := by
  intro g
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (((T.detFieldHom g)⁻¹ : kˣ) : k)
    (by decide : 0 < 2)
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hr
    exact Units.ne_zero ((T.detFieldHom g)⁻¹) hr.symm
  exact ⟨⟨(g, Units.mk0 r hr0), Units.ext (by simpa [pow_two] using hr)⟩, rfl⟩

/-- Pulling back `T` to `detRootCover` and twisting by `detRootCoverChar` produces a `det = 1`
rank-two trace whose squared trace at `(g, u)` is `T.pairedTrace g`, independent of `u`. -/
theorem comap_detRootCover_normalize (T : RankTwoTrace Γ k) :
    let T' := (T.comap T.detRootCoverProj).twist ((Units.coeHom k).comp T.detRootCoverChar)
    (∀ x, T'.twiceDet x = 2) ∧ (∀ x, T'.trace x ^ 2 = T.pairedTrace (T.detRootCoverProj x)) := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  have hdet : ∀ x : T.detRootCover,
      T.detRootCoverChar x ^ 2 = ((T.comap T.detRootCoverProj).detHom x)⁻¹ := fun x => x.property
  refine ⟨(T.comap T.detRootCoverProj).normalize_twiceDet T.detRootCoverChar hdet, fun x => ?_⟩
  exact (T.comap T.detRootCoverProj).normalize_trace_sq T.detRootCoverChar hdet x

end FieldNormalization

end RankTwoTrace

/-! ### Semisimplicity of character twists and `GL₂` to `SL₂` normalization -/

section GLTwist

variable {Γ k : Type*} [Group Γ] [Field k]

/-- Twisting a representation by a linear character preserves and reflects semisimplicity,
because both representations have order-isomorphic subrepresentation lattices. -/
theorem isSemisimpleRepresentation_charTwist_iff {V : Type*} [AddCommGroup V] [Module k V]
    (χ : Γ →* kˣ) (ρ : Representation k Γ V) :
    (Representation.charTwist χ ρ).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation := by
  let e := Representation.subrepresentationCharTwistOrderIso χ ρ
  constructor <;> intro h
  · refine ⟨fun S => ?_⟩
    obtain ⟨C, hC⟩ := exists_isCompl (e.symm S)
    exact ⟨e C, by simpa using hC.map e⟩
  · refine ⟨fun S => ?_⟩
    obtain ⟨C, hC⟩ := exists_isCompl (e S)
    exact ⟨e.symm C, by simpa using hC.map e.symm⟩

/-- Scalar twist of a `GL₂(k)` homomorphism `ρ : Γ →* GL₂(k)` by `α : Γ →* kˣ`. -/
def scaleGL (α : Γ →* kˣ) (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 2) k) :
    Γ →* Matrix.GeneralLinearGroup (Fin 2) k where
  toFun g := Units.mk ((α g : k) • (ρ g).val) ((α g⁻¹ : k) • ((ρ g)⁻¹).val)
    (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, ← map_mul,
        mul_inv_cancel, map_one, Units.val_one, one_smul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one])
    (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, ← map_mul,
        inv_mul_cancel, map_one, Units.val_one, one_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one])
  map_one' := by
    apply Units.ext
    simp
  map_mul' a b := by
    apply Units.ext
    change (α (a * b) : k) • (ρ (a * b)).val =
      ((α a : k) • (ρ a).val) * ((α b : k) • (ρ b).val)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]

@[simp]
theorem scaleGL_val (α : Γ →* kˣ) (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 2) k) (g : Γ) :
    (scaleGL α ρ g).val = (α g : k) • (ρ g).val := rfl

theorem ofGL_scaleGL (α : Γ →* kˣ) (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 2) k) :
    Representation.ofGL (scaleGL α ρ) = Representation.charTwist α (Representation.ofGL ρ) := by
  ext g v i
  simp [Representation.charTwist_apply, Representation.ofGL_apply]

/-- Twisting a semisimple `GL₂(k)` representation by `α : Γ →* kˣ` with `α g ^ 2 = (det ρ g)⁻¹`
yields a semisimple `SL₂(k)` representation whose squared traces equal `tr(ρ g) * tr(ρ g⁻¹)`. -/
theorem exists_specialLinearRep_of_gl_sqrt [CharZero k]
    (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 2) k)
    (hss : (Representation.ofGL ρ).IsSemisimpleRepresentation)
    (α : Γ →* kˣ) (hα : ∀ g, (α g : k) ^ 2 * (ρ g).val.det = 1) :
    ∃ σ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k,
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp σ)).IsSemisimpleRepresentation ∧
      (∀ g, (σ g).val.trace = (α g : k) * (ρ g).val.trace) ∧
      (∀ g, (σ g).val.trace ^ 2 = (ρ g).val.trace * (ρ g⁻¹).val.trace) := by
  have hdet (g : Γ) : (scaleGL α ρ g).val.det = 1 := by
    simp only [scaleGL_val, Matrix.det_smul, Fintype.card_fin, hα g]
  let σ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k :=
    { toFun := fun g => ⟨(scaleGL α ρ g).val, hdet g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (congrArg Units.val ((scaleGL α ρ).map_mul a b)) }
  have hcomp : Matrix.SpecialLinearGroup.toGL.comp σ = scaleGL α ρ :=
    MonoidHom.ext fun _ => Units.ext rfl
  have hss' :
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp σ)).IsSemisimpleRepresentation := by
    rw [hcomp, ofGL_scaleGL]
    exact (isSemisimpleRepresentation_charTwist_iff α (Representation.ofGL ρ)).mpr hss
  have htr : ∀ g, (σ g).val.trace = (α g : k) * (ρ g).val.trace := fun g => by
    change ((α g : k) • (ρ g).val).trace = _
    rw [Matrix.trace_smul, smul_eq_mul]
  refine ⟨σ, hss', htr, fun g => ?_⟩
  let _ : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  let T := matrixTrace ρ
  have hα' : ∀ x, α x ^ 2 = (T.detHom x)⁻¹ := fun x => by
    apply Units.ext
    have hd : (T.detHom x : k) = (ρ x).val.det := matrixTrace_det ρ x
    apply mul_right_cancel₀ (T.det_isUnit x).ne_zero
    have hmul : (((T.detHom x)⁻¹ : kˣ) : k) * (T.detHom x : k) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    change ((α x ^ 2 : kˣ) : k) * (T.detHom x : k) = (((T.detHom x)⁻¹ : kˣ) : k) * (T.detHom x : k)
    rw [hmul, Units.val_pow_eq_pow_val, hd]
    exact hα x
  have hsq := T.normalize_trace_sq α hα' g
  rw [htr g]
  simpa [T, matrixTrace, RankTwoTrace.pairedTrace] using hsq

end GLTwist

/-! ### Part 2: Paired-trace subalgebras, integrality, and `SL₂` realization preserving pins -/

section PairedAlgebraAndLift

variable {Γ R A : Type*} [Group Γ] [CommRing R] [CommRing A] [Algebra R A]

/-- The full `R`-subalgebra of `A` generated by all trace values `T.trace g`. -/
def fullTraceAlgebra (T : RankTwoTrace Γ A) : Subalgebra R A :=
  Algebra.adjoin R (Set.range T.trace)

/-- The `R`-subalgebra of `A` generated by paired traces `T.trace g * T.trace g⁻¹`. -/
def pairedAlgebra (T : RankTwoTrace Γ A) : Subalgebra R A :=
  Algebra.adjoin R (Set.range T.pairedTrace)

/-- The `R`-subalgebra of `A` generated by polarized trace pairs `T.trace g * T.trace h`. -/
def pairProductAlgebra (T : RankTwoTrace Γ A) : Subalgebra R A :=
  Algebra.adjoin R (Set.range fun p : Γ × Γ => T.trace p.fst * T.trace p.snd)

theorem squareAlgebra_le_pairProductAlgebra (T : RankTwoTrace Γ A) :
    squareAlgebra (R := R) T.trace ≤ pairProductAlgebra (R := R) T := by
  apply Algebra.adjoin_le
  rintro _ ⟨g, rfl⟩
  exact Algebra.subset_adjoin ⟨(g, g), (sq (T.trace g)).symm⟩

theorem pairedAlgebra_le_pairProductAlgebra (T : RankTwoTrace Γ A) :
    pairedAlgebra (R := R) T ≤ pairProductAlgebra (R := R) T := by
  apply Algebra.adjoin_le
  rintro _ ⟨g, rfl⟩
  exact Algebra.subset_adjoin ⟨(g, g⁻¹), rfl⟩

theorem pairProductAlgebra_le_fullTraceAlgebra (T : RankTwoTrace Γ A) :
    pairProductAlgebra (R := R) T ≤ fullTraceAlgebra (R := R) T := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨g, h⟩, rfl⟩
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨g, rfl⟩) (Algebra.subset_adjoin ⟨h, rfl⟩)

theorem squareAlgebra_le_fullTraceAlgebra (T : RankTwoTrace Γ A) :
    squareAlgebra (R := R) T.trace ≤ fullTraceAlgebra (R := R) T :=
  (squareAlgebra_le_pairProductAlgebra T).trans (pairProductAlgebra_le_fullTraceAlgebra T)

/-- For a determinant-one trace (with `2` regular in `A`), `pairedAlgebra = squareAlgebra`. -/
theorem pairedAlgebra_eq_squareAlgebra (T : RankTwoTrace Γ A)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2) :
    pairedAlgebra (R := R) T = squareAlgebra (R := R) T.trace := by
  have hfun : T.pairedTrace = fun g => T.trace g ^ 2 := funext (T.pairedTrace_eq_sq h2 hdet)
  simp only [pairedAlgebra, squareAlgebra, hfun]

/-- Any intermediate subalgebra `S` containing `squareAlgebra` makes `fullTraceAlgebra` integral
over `S`. -/
theorem isIntegral_fullTraceAlgebra_of_square_le (T : RankTwoTrace Γ A)
    {S : Subalgebra R A} (hsq : squareAlgebra (R := R) T.trace ≤ S)
    (hle : S ≤ fullTraceAlgebra (R := R) T) :
    letI : Algebra S (fullTraceAlgebra (R := R) T) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    Algebra.IsIntegral S (fullTraceAlgebra (R := R) T) := by
  let _ : Algebra S (fullTraceAlgebra (R := R) T) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  refine ⟨fun x => ?_⟩
  have hmem : x.val ∈ fullTraceAlgebra (R := R) T := x.property
  have hadj : ∀ y (hy : y ∈ fullTraceAlgebra (R := R) T),
      IsIntegral S (⟨y, hy⟩ : fullTraceAlgebra (R := R) T) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨g, rfl⟩ := hz
      refine IsIntegral.of_pow (by decide : 0 < 2) ?_
      have hg2 : T.trace g ^ 2 ∈ S := hsq (Algebra.subset_adjoin ⟨g, rfl⟩)
      have heq : (⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : fullTraceAlgebra (R := R) T) ^ 2 =
          algebraMap S (fullTraceAlgebra (R := R) T) ⟨T.trace g ^ 2, hg2⟩ := Subtype.ext rfl
      rw [heq]
      exact isIntegral_algebraMap
    | algebraMap r =>
      have heq : (⟨algebraMap R A r, Subalgebra.algebraMap_mem _ r⟩ : fullTraceAlgebra (R := R) T) =
          algebraMap S (fullTraceAlgebra (R := R) T) (algebraMap R S r) := Subtype.ext rfl
      rw [heq]
      exact isIntegral_algebraMap
    | add a b ha hb iha ihb =>
      exact iha.add ihb
    | mul a b ha hb iha ihb =>
      exact iha.mul ihb
  exact hadj x.val hmem

/-- Lying-over lifting of a ring homomorphism along any injective integral ring extension
into an algebraically closed field, preserving all pin denominators. -/
theorem exists_ringHom_over_of_isIntegral {B C K : Type*} [CommRing B] [CommRing C]
    [Algebra B C] [Algebra.IsIntegral B C] [FaithfulSMul B C]
    [Field K] [IsAlgClosed K] (χ : B →+* K) :
    ∃ ψ : C →+* K,
      ψ.comp (algebraMap B C) = χ ∧
      (pinDenominators ψ).comap (algebraMap B C) = pinDenominators χ := by
  let p := RingHom.ker χ
  let _ : p.IsPrime := RingHom.ker_isPrime χ
  obtain ⟨⟨q, hq, hqp⟩⟩ := (inferInstance : Nonempty (p.primesOver C))
  let _ : q.IsPrime := hq
  let _ : q.LiesOver p := hqp
  let _ : Algebra (B ⧸ p) K := χ.kerLift.toAlgebra
  let _ : Module.IsTorsionFree (B ⧸ p) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr χ.kerLift_injective
  let _ : Module.IsTorsionFree (B ⧸ p) (C ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  let lift : (C ⧸ q) →ₐ[B ⧸ p] K := IsAlgClosed.lift
  let ψ : C →+* K := lift.toRingHom.comp (Ideal.Quotient.mk q)
  have hcomp : ψ.comp (algebraMap B C) = χ := by
    ext r
    exact lift.commutes (Ideal.Quotient.mk p r)
  refine ⟨ψ, hcomp, ?_⟩
  ext r
  simp [mem_pinDenominators, ← RingHom.comp_apply, hcomp]

/-- General lifting theorem: for any subalgebra `S` sandwiched between `squareAlgebra` and
`fullTraceAlgebra` of a determinant-one rank-two trace, every field point `χ : S →+* k` over an
algebraically closed characteristic-zero field lifts to a point `ψ` of `fullTraceAlgebra`
preserving all pin denominators, and is realized by a semisimple `SL₂(k)` representation. -/
theorem exists_specialLinearRep_of_subalgebraPoint {k : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] (T : RankTwoTrace Γ A) {S : Subalgebra R A}
    (hsq : squareAlgebra (R := R) T.trace ≤ S) (hle : S ≤ fullTraceAlgebra (R := R) T)
    (hdet : ∀ g, T.twiceDet g = 2) (χ : S →+* k) :
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* k)
      (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k),
      ψ.comp (Subalgebra.inclusion hle).toRingHom = χ ∧
      (pinDenominators ψ).comap (Subalgebra.inclusion hle).toRingHom = pinDenominators χ ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = ψ ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (∀ g, (ρ g).val.trace ^ 2 = χ ⟨T.trace g ^ 2, hsq (Algebra.subset_adjoin ⟨g, rfl⟩)⟩) := by
  let _ : Algebra S (fullTraceAlgebra (R := R) T) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : Algebra.IsIntegral S (fullTraceAlgebra (R := R) T) :=
    isIntegral_fullTraceAlgebra_of_square_le T hsq hle
  have _ : FaithfulSMul S (fullTraceAlgebra (R := R) T) :=
    (faithfulSMul_iff_algebraMap_injective S (fullTraceAlgebra (R := R) T)).mpr
      (Subalgebra.inclusion_injective hle)
  obtain ⟨ψ, hcomp, hpin⟩ := exists_ringHom_over_of_isIntegral (B := S)
    (C := fullTraceAlgebra (R := R) T) χ
  obtain ⟨ρ, hss, hρ⟩ := T.exists_specialLinearRep_of_point
    (fullTraceAlgebra (R := R) T).toSubring (fun g => Algebra.subset_adjoin ⟨g, rfl⟩) ψ hdet
  refine ⟨ψ, ρ, hcomp, hpin, hss, hρ, fun g => ?_⟩
  rw [hρ g, ← map_pow]
  have hval : (⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : fullTraceAlgebra (R := R) T) ^ 2 =
      algebraMap S (fullTraceAlgebra (R := R) T)
        ⟨T.trace g ^ 2, hsq (Algebra.subset_adjoin ⟨g, rfl⟩)⟩ := Subtype.ext rfl
  rw [hval]
  exact DFunLike.congr_fun hcomp ⟨T.trace g ^ 2, hsq (Algebra.subset_adjoin ⟨g, rfl⟩)⟩

/-- Every algebraically closed characteristic-zero field point of `squareAlgebra` lifts to a
semisimple `SL₂(k)` representation preserving all pin denominators. -/
theorem exists_specialLinearRep_of_squareAlgebraPoint {k : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] (T : RankTwoTrace Γ A) (hdet : ∀ g, T.twiceDet g = 2)
    (χ : squareAlgebra (R := R) T.trace →+* k) :
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* k)
      (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k),
      ψ.comp (Subalgebra.inclusion (squareAlgebra_le_fullTraceAlgebra T)).toRingHom = χ ∧
      (pinDenominators ψ).comap
        (Subalgebra.inclusion (squareAlgebra_le_fullTraceAlgebra T)).toRingHom =
        pinDenominators χ ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = ψ ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (∀ g, (ρ g).val.trace ^ 2 = χ (T.squareValue (R := R) g)) :=
  exists_specialLinearRep_of_subalgebraPoint T le_rfl (squareAlgebra_le_fullTraceAlgebra T) hdet χ

/-- Every algebraically closed characteristic-zero field point of `pairedAlgebra` lifts to a
semisimple `SL₂(k)` representation whose squared traces match the paired traces and which
preserves all pin denominators. -/
theorem exists_specialLinearRep_of_pairedAlgebraPoint {k : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] (T : RankTwoTrace Γ A) (h2 : ∀ x : A, 2 * x = 0 → x = 0)
    (hdet : ∀ g, T.twiceDet g = 2) (χ : pairedAlgebra (R := R) T →+* k) :
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* k)
      (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k),
      ψ.comp (Subalgebra.inclusion
        ((pairedAlgebra_le_pairProductAlgebra T).trans
          (pairProductAlgebra_le_fullTraceAlgebra T))).toRingHom = χ ∧
      (pinDenominators ψ).comap (Subalgebra.inclusion
        ((pairedAlgebra_le_pairProductAlgebra T).trans
          (pairProductAlgebra_le_fullTraceAlgebra T))).toRingHom = pinDenominators χ ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = ψ ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (∀ g, (ρ g).val.trace ^ 2 = χ ⟨T.pairedTrace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) := by
  have hsq : squareAlgebra (R := R) T.trace ≤ pairedAlgebra (R := R) T :=
    (pairedAlgebra_eq_squareAlgebra (R := R) T h2 hdet).symm.le
  have hle : pairedAlgebra (R := R) T ≤ fullTraceAlgebra (R := R) T :=
    (pairedAlgebra_le_pairProductAlgebra T).trans (pairProductAlgebra_le_fullTraceAlgebra T)
  obtain ⟨ψ, ρ, hcomp, hpin, hss, hρ, hρ2⟩ :=
    exists_specialLinearRep_of_subalgebraPoint T hsq hle hdet χ
  refine ⟨ψ, ρ, hcomp, hpin, hss, hρ, fun g => ?_⟩
  rw [hρ2 g]
  congr 1
  exact Subtype.ext (T.pairedTrace_eq_sq h2 hdet g).symm

end PairedAlgebraAndLift

/-! ### Part 3: Uniqueness up to central sign twist and `PGL₂` invariance -/

section SignTwistRigidity

variable {Γ R : Type*} [Group Γ] [CommRing R]

/-- Commutator trace identity for a determinant-one rank-two trace:
`T(a b a⁻¹ b⁻¹) = T(a)^2 + T(b)^2 + T(ab)^2 - T(a) T(b) T(ab) - 2`. -/
theorem RankTwoTrace.trace_commutator (T : RankTwoTrace Γ R)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2) (a b : Γ) :
    T.trace (a * b * a⁻¹ * b⁻¹) =
      T.trace a ^ 2 + T.trace b ^ 2 + T.trace (a * b) ^ 2 -
        T.trace a * T.trace b * T.trace (a * b) - 2 := by
  have h1 := T.trace_mul_add_trace_mul_inv h2 hdet (a * b) (a⁻¹ * b⁻¹)
  have hinv_ab : T.trace (a⁻¹ * b⁻¹) = T.trace (a * b) := by
    have : (b * a)⁻¹ = a⁻¹ * b⁻¹ := by group
    rw [← this, T.trace_inv_of_twiceDet_eq_two h2 hdet, T.cyclic]
  have hmul1 : (a * b) * (a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ := by group
  have hmul2 : (a * b) * (a⁻¹ * b⁻¹)⁻¹ = a * b * b * a := by group
  rw [hmul1, hmul2, hinv_ab] at h1
  have haa : T.trace (a * a) = T.trace a ^ 2 - 2 := by
    have := hdet a
    simp only [RankTwoTrace.twiceDet] at this
    linear_combination -this
  have hrec1 : T.trace (a * a * b * b) = T.trace b * T.trace (a * a * b) - T.trace (a * a) := by
    have hr := T.recurrence_twice (a * a) b
    rw [hdet b] at hr
    exact sub_eq_zero.mp (h2 _ (by linear_combination hr))
  have hrec2 : T.trace (a * a * b) = T.trace a * T.trace (a * b) - T.trace b := by
    have hr := T.recurrence_twice b a
    rw [hdet a, T.cyclic b a] at hr
    have hcyc : T.trace (b * a * a) = T.trace (a * a * b) := by
      rw [mul_assoc, T.cyclic b (a * a)]
    rw [hcyc] at hr
    exact sub_eq_zero.mp (h2 _ (by linear_combination hr))
  have hcyc : T.trace (a * b * b * a) = T.trace (a * a * b * b) := by
    rw [T.cyclic (a * b * b) a]
    simp only [mul_assoc]
  rw [hcyc, hrec1, hrec2, haa] at h1
  linear_combination h1

/-- Equal squared traces for determinant-one rank-two traces automatically force equal triple
products `T(g) T(h) T(g * h)`. -/
theorem RankTwoTrace.triple_trace_eq_of_sq_eq (T₁ T₂ : RankTwoTrace Γ R)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (hd₁ : ∀ g, T₁.twiceDet g = 2) (hd₂ : ∀ g, T₂.twiceDet g = 2)
    (hsq : ∀ g, T₁.trace g ^ 2 = T₂.trace g ^ 2) (g h : Γ) :
    T₁.trace g * T₁.trace h * T₁.trace (g * h) = T₂.trace g * T₂.trace h * T₂.trace (g * h) := by
  have id1 := T₁.trace_mul_add_trace_mul_inv h2 hd₁ g h
  have id2 := T₂.trace_mul_add_trace_mul_inv h2 hd₂ g h
  have hs1 : T₁.trace (g * h⁻¹) ^ 2 = (T₁.trace g * T₁.trace h - T₁.trace (g * h)) ^ 2 := by
    congr 1; linear_combination id1
  have hs2 : T₂.trace (g * h⁻¹) ^ 2 = (T₂.trace g * T₂.trace h - T₂.trace (g * h)) ^ 2 := by
    congr 1; linear_combination id2
  have h2eq : 2 * (T₁.trace g * T₁.trace h * T₁.trace (g * h) -
      T₂.trace g * T₂.trace h * T₂.trace (g * h)) = 0 := by
    linear_combination (hs1 - hs2 - hsq (g * h⁻¹)) +
      T₂.trace g ^ 2 * hsq h + hsq g * T₁.trace h ^ 2 + hsq (g * h)
  exact sub_eq_zero.mp (h2 _ h2eq)

/-- Equal squared traces for determinant-one rank-two traces automatically force identical
commutator traces `T(g h g⁻¹ h⁻¹)`. -/
theorem RankTwoTrace.commutator_trace_eq_of_sq_eq (T₁ T₂ : RankTwoTrace Γ R)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (hd₁ : ∀ g, T₁.twiceDet g = 2) (hd₂ : ∀ g, T₂.twiceDet g = 2)
    (hsq : ∀ g, T₁.trace g ^ 2 = T₂.trace g ^ 2) (g h : Γ) :
    T₁.trace (g * h * g⁻¹ * h⁻¹) = T₂.trace (g * h * g⁻¹ * h⁻¹) := by
  rw [T₁.trace_commutator h2 hd₁ g h, T₂.trace_commutator h2 hd₂ g h, hsq g, hsq h, hsq (g * h),
    RankTwoTrace.triple_trace_eq_of_sq_eq T₁ T₂ h2 hd₁ hd₂ hsq g h]

section SL2Helpers

variable {k : Type*} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k
local notation "Mat" => Matrix (Fin 2) (Fin 2) k

/-- The rank-two trace of an `SL₂(k)` representation. -/
def sl2Trace (ρ : Γ →* SL₂) : RankTwoTrace Γ k :=
  matrixTrace (Matrix.SpecialLinearGroup.toGL.comp ρ)

@[simp]
theorem sl2Trace_trace (ρ : Γ →* SL₂) (g : Γ) : (sl2Trace ρ).trace g = (ρ g).val.trace := rfl

theorem sl2Trace_twiceDet (ρ : Γ →* SL₂) (g : Γ) : (sl2Trace ρ).twiceDet g = 2 := by
  change (ρ g).val.trace ^ 2 - (ρ (g * g)).val.trace = 2
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, matrix_twiceDet, (ρ g).det_coe, mul_one]

theorem sl2_trace_inv (A : SL₂) : (A⁻¹).val.trace = A.val.trace := by
  simp [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ring

/-- The adjoint (`PGL₂`) representation of `ρ : Γ →* SL₂(k)` on `End_k(k²)`, factoring through
projective conjugation. -/
def adRep (ρ : Γ →* SL₂) : Representation k Γ ((Fin 2 → k) →ₗ[k] (Fin 2 → k)) :=
  Representation.linHom (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ))
    (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ))

/-- The character of `adRep ρ` is the squared trace `tr(ρ g)^2`. -/
theorem adRep_character (ρ : Γ →* SL₂) (g : Γ) :
    (adRep ρ).character g = (ρ g).val.trace ^ 2 := by
  rw [adRep, Representation.character_linHom, Representation.character_ofGL_apply,
    Representation.character_ofGL_apply]
  change (ρ g⁻¹).val.trace * (ρ g).val.trace = _
  rw [map_inv, sl2_trace_inv, sq]

/-- Central character twists do not change the adjoint (`PGL₂`) representation. -/
theorem adRep_charTwist (ε : Γ →* kˣ) (ρ : Γ →* SL₂) :
    Representation.linHom
      (Representation.charTwist ε (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)))
      (Representation.charTwist ε (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ))) =
      adRep ρ := by
  ext g f v i
  simp only [adRep, Representation.linHom_apply, Representation.charTwist_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, ← Units.val_mul, ← map_mul,
    inv_mul_cancel, map_one, Units.val_one, one_smul]

/-- Representations with equal squared traces have equivalent adjoint (`PGL₂`) semisimplifications
in characteristic zero. -/
theorem nonempty_equiv_semisimplification_adRep_of_sq_eq [CharZero k]
    (ρ₁ ρ₂ : Γ →* SL₂) (hsq : ∀ g, (ρ₁ g).val.trace ^ 2 = (ρ₂ g).val.trace ^ 2) :
    Nonempty ((adRep ρ₁).semisimplification.Equiv (adRep ρ₂).semisimplification) := by
  rw [Representation.nonempty_equiv_semisimplification_iff_charpoly_eq]
  intro g
  apply Representation.charpoly_eq_of_character_pow_eq rfl
  intro j _ _
  rw [adRep_character, adRep_character, hsq]

private theorem sl2_det_entries (A : SL₂) :
    A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact A.det_coe

private theorem sl2_sq_eq (A : SL₂) : A.val * A.val = A.val.trace • A.val - 1 := by
  have hd := sl2_det_entries A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two]
  · linear_combination -hd
  · ring
  · ring
  · linear_combination -hd

private theorem sl2_mul_comm_eq (A B : SL₂) :
    B.val * A.val = A.val.trace • B.val + B.val.trace • A.val +
      ((A * B).val.trace - A.val.trace * B.val.trace) • (1 : Mat) - A.val * B.val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two] <;>
    ring

private def sl2BasisVec (A B : SL₂) : Fin 4 → Mat :=
  ![1, A.val, B.val, (A * B).val]

private def sl2TraceMat (A B : SL₂) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j =>
    match j with
    | 0 => sl2BasisVec A B i 0 0
    | 1 => sl2BasisVec A B i 1 0
    | 2 => sl2BasisVec A B i 0 1
    | 3 => sl2BasisVec A B i 1 1

private theorem sl2TraceMat_mulVec (A B : SL₂) (X : Mat) :
    (sl2TraceMat A B).mulVec ![X 0 0, X 0 1, X 1 0, X 1 1] =
      ![X.trace, (X * A.val).trace, (X * B.val).trace, (X * (A * B).val).trace] := by
  ext i
  fin_cases i <;>
    simp [sl2TraceMat, sl2BasisVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private theorem sl2TraceMat_det (A B : SL₂) :
    (sl2TraceMat A B).det = (A * B * A⁻¹ * B⁻¹).val.trace - 2 := by
  have hdA := sl2_det_entries A
  have hdB := sl2_det_entries B
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hrow0 : sl2TraceMat A B 0 0 = 1 := by simp [sl2TraceMat, sl2BasisVec]
  have hrow1 : sl2TraceMat A B 0 1 = 0 := by simp [sl2TraceMat, sl2BasisVec]
  have hrow2 : sl2TraceMat A B 0 2 = 0 := by simp [sl2TraceMat, sl2BasisVec]
  have hrow3 : sl2TraceMat A B 0 3 = 1 := by simp [sl2TraceMat, sl2BasisVec]
  rw [hrow0, hrow1, hrow2, hrow3]
  have hsa0 : ∀ j : Fin 3, (0 : Fin 4).succAbove j = j.succ := fun _ => rfl
  have hsa3 : ∀ j : Fin 3, (3 : Fin 4).succAbove j = j.castSucc := fun j => by
    fin_cases j <;> rfl
  simp only [zero_mul, mul_zero, add_zero, mul_one, Matrix.det_fin_three,
    Matrix.submatrix_apply, hsa0, hsa3, sl2TraceMat, sl2BasisVec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  norm_num
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination -2 * (A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0) * hdB - 2 * hdA

private theorem sl2_eq_zero_of_traces_zero {A B : SL₂}
    (hcomm : (A * B * A⁻¹ * B⁻¹).val.trace ≠ 2) {X : Mat}
    (h0 : X.trace = 0) (h1 : (X * A.val).trace = 0)
    (h2 : (X * B.val).trace = 0) (h3 : (X * (A * B).val).trace = 0) : X = 0 := by
  have hdet : IsUnit (sl2TraceMat A B).det := by
    rw [isUnit_iff_ne_zero, sl2TraceMat_det]
    exact sub_ne_zero.mpr hcomm
  have hmv : (sl2TraceMat A B).mulVec ![X 0 0, X 0 1, X 1 0, X 1 1] = 0 := by
    rw [sl2TraceMat_mulVec, h0, h1, h2, h3]
    ext i; fin_cases i <;> rfl
  have hv : ![X 0 0, X 0 1, X 1 0, X 1 1] = 0 := by
    calc ![X 0 0, X 0 1, X 1 0, X 1 1]
        = ((sl2TraceMat A B)⁻¹ * sl2TraceMat A B).mulVec ![X 0 0, X 0 1, X 1 0, X 1 1] := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (sl2TraceMat A B)⁻¹.mulVec ((sl2TraceMat A B).mulVec ![X 0 0, X 0 1, X 1 0, X 1 1]) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact congrFun hv 3

private theorem sl2BasisVec_linearIndependent {A B : SL₂}
    (hcomm : (A * B * A⁻¹ * B⁻¹).val.trace ≠ 2) :
    LinearIndependent k (sl2BasisVec A B) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdet : IsUnit (sl2TraceMat A B)ᵀ.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, sl2TraceMat_det]
    exact sub_ne_zero.mpr hcomm
  have hmv : (sl2TraceMat A B)ᵀ.mulVec c = 0 := by
    ext j
    have h00 := congrFun (congrFun hc 0) 0
    have h10 := congrFun (congrFun hc 1) 0
    have h01 := congrFun (congrFun hc 0) 1
    have h11 := congrFun (congrFun hc 1) 1
    fin_cases j
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sl2TraceMat, Matrix.of_apply,
        Fin.sum_univ_four, Pi.zero_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.zero_apply] at h00
      linear_combination h00
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sl2TraceMat, Matrix.of_apply,
        Fin.sum_univ_four, Pi.zero_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.zero_apply] at h10
      linear_combination h10
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sl2TraceMat, Matrix.of_apply,
        Fin.sum_univ_four, Pi.zero_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.zero_apply] at h01
      linear_combination h01
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sl2TraceMat, Matrix.of_apply,
        Fin.sum_univ_four, Pi.zero_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Matrix.zero_apply] at h11
      linear_combination h11
  have hc0 : c = 0 := by
    calc c = ((sl2TraceMat A B)ᵀ⁻¹ * (sl2TraceMat A B)ᵀ).mulVec c := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (sl2TraceMat A B)ᵀ⁻¹.mulVec ((sl2TraceMat A B)ᵀ.mulVec c) := by
            rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  intro i
  exact congrFun hc0 i

private noncomputable def sl2Basis {A B : SL₂}
    (hcomm : (A * B * A⁻¹ * B⁻¹).val.trace ≠ 2) : Module.Basis (Fin 4) k Mat :=
  basisOfLinearIndependentOfCardEqFinrank (sl2BasisVec_linearIndependent hcomm)
    (by simp [Module.finrank_matrix])

private theorem sl2Basis_apply {A B : SL₂} (hcomm : (A * B * A⁻¹ * B⁻¹).val.trace ≠ 2)
    (i : Fin 4) : sl2Basis hcomm i = sl2BasisVec A B i := by
  simp [sl2Basis]

private theorem sl2_exists_algEquiv_of_traces {A₁ B₁ A₂ B₂ : SL₂}
    (hA : A₁.val.trace = A₂.val.trace) (hB : B₁.val.trace = B₂.val.trace)
    (hAB : (A₁ * B₁).val.trace = (A₂ * B₂).val.trace)
    (hcomm₁ : (A₁ * B₁ * A₁⁻¹ * B₁⁻¹).val.trace ≠ 2)
    (hcomm₂ : (A₂ * B₂ * A₂⁻¹ * B₂⁻¹).val.trace ≠ 2) :
    ∃ Φ : Mat ≃ₐ[k] Mat,
      Φ A₁.val = A₂.val ∧ Φ B₁.val = B₂.val ∧ ∀ X, (Φ X).trace = X.trace := by
  let b₁ := sl2Basis hcomm₁
  let b₂ := sl2Basis hcomm₂
  let e : Mat ≃ₗ[k] Mat := b₁.equiv b₂ (Equiv.refl (Fin 4))
  have he (i : Fin 4) : e (sl2BasisVec A₁ B₁ i) = sl2BasisVec A₂ B₂ i := by
    rw [← sl2Basis_apply hcomm₁, ← sl2Basis_apply hcomm₂]
    change (b₁.equiv b₂ (Equiv.refl (Fin 4))) (b₁ i) = b₂ i
    simp
  have hAB' : (A₁.val * B₁.val).trace = (A₂.val * B₂.val).trace := hAB
  have he0 : e 1 = 1 := he 0
  have he1 : e A₁.val = A₂.val := he 1
  have he2 : e B₁.val = B₂.val := he 2
  have he3 : e (A₁.val * B₁.val) = A₂.val * B₂.val := by
    simpa [sl2BasisVec] using he 3
  have hBA : e (B₁.val * A₁.val) = B₂.val * A₂.val := by
    rw [sl2_mul_comm_eq A₁ B₁, sl2_mul_comm_eq A₂ B₂]
    simp only [map_sub, map_add, map_smul, he0, he1, he2, he3, hA, hB, hAB]
  have hAA : e (A₁.val * A₁.val) = A₂.val * A₂.val := by
    rw [sl2_sq_eq A₁, sl2_sq_eq A₂]
    simp only [map_sub, map_smul, he0, he1, hA]
  have hBB : e (B₁.val * B₁.val) = B₂.val * B₂.val := by
    rw [sl2_sq_eq B₁, sl2_sq_eq B₂]
    simp only [map_sub, map_smul, he0, he2, hB]
  have hABA : e (A₁.val * B₁.val * A₁.val) = A₂.val * B₂.val * A₂.val := by
    have h1 : A₁.val * B₁.val * A₁.val = A₁.val * (B₁.val * A₁.val) := mul_assoc _ _ _
    have h2 : A₂.val * B₂.val * A₂.val = A₂.val * (B₂.val * A₂.val) := mul_assoc _ _ _
    rw [h1, h2, sl2_mul_comm_eq A₁ B₁, sl2_mul_comm_eq A₂ B₂]
    simp only [mul_sub, mul_add, Matrix.mul_smul, mul_one, ← mul_assoc, sl2_sq_eq,
      sub_mul, Matrix.smul_mul, one_mul, map_sub, map_add, map_smul, he0, he1, he2, he3,
      hA, hB, hAB]
  have hABB : e (A₁.val * B₁.val * B₁.val) = A₂.val * B₂.val * B₂.val := by
    rw [mul_assoc, mul_assoc, sl2_sq_eq B₁, sl2_sq_eq B₂]
    simp only [mul_sub, Matrix.mul_smul, mul_one, map_sub, map_smul, he1, he3, hB]
  have hAAB : e (A₁.val * (A₁.val * B₁.val)) = A₂.val * (A₂.val * B₂.val) := by
    rw [← mul_assoc, ← mul_assoc, sl2_sq_eq A₁, sl2_sq_eq A₂]
    simp only [sub_mul, Matrix.smul_mul, one_mul, map_sub, map_smul, he2, he3, hA]
  have hBAB : e (B₁.val * (A₁.val * B₁.val)) = B₂.val * (A₂.val * B₂.val) := by
    rw [← mul_assoc, ← mul_assoc, sl2_mul_comm_eq A₁ B₁, sl2_mul_comm_eq A₂ B₂]
    simp only [sub_mul, add_mul, Matrix.smul_mul, one_mul, sl2_sq_eq, mul_assoc, mul_sub,
      Matrix.mul_smul, mul_one, map_sub, map_add, map_smul, he0, he1, he2, he3, hA, hB, hAB]
  have hABAB : e (A₁.val * B₁.val * (A₁.val * B₁.val)) = A₂.val * B₂.val * (A₂.val * B₂.val) := by
    have h1 := sl2_sq_eq (A₁ * B₁)
    have h2 := sl2_sq_eq (A₂ * B₂)
    simp only [Matrix.SpecialLinearGroup.coe_mul] at h1 h2
    rw [h1, h2]
    simp only [map_sub, map_smul, he0, he3, hAB']
  have hmul_basis (i j : Fin 4) : e (b₁ i * b₁ j) = e (b₁ i) * e (b₁ j) := by
    rw [sl2Basis_apply hcomm₁ i, sl2Basis_apply hcomm₁ j, he i, he j]
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisVec, he0, he1, he2, he3, hAA, hBB, hBA, hAAB, hBAB, hABA, hABB, hABAB]
  have hmul (X Y : Mat) : e (X * Y) = e X * e Y := by
    rw [← b₁.sum_repr X, ← b₁.sum_repr Y]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum,
      map_smul, hmul_basis]
  let Φ : Mat ≃ₐ[k] Mat := AlgEquiv.ofLinearEquiv e hmul
  refine ⟨Φ, he1, he2, fun X => ?_⟩
  rw [← b₁.sum_repr X]
  simp only [map_sum, map_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  change (e (sl2Basis hcomm₁ i)).trace = (sl2Basis hcomm₁ i).trace
  rw [sl2Basis_apply hcomm₁ i, he i]
  fin_cases i <;> simp [sl2BasisVec, hA, hB, hAB']

private theorem nonDihedral_exists_algEquiv_match [CharZero k]
    (ρ₁ ρ₂ : Γ →* SL₂) (hsq : ∀ g, (ρ₁ g).val.trace ^ 2 = (ρ₂ g).val.trace ^ 2)
    {a b : Γ} (ha : (ρ₁ a).val.trace ≠ 0) (hb : (ρ₁ b).val.trace ≠ 0)
    (hab : (ρ₁ (a * b)).val.trace ≠ 0)
    (hcomm : (ρ₁ (a * b * a⁻¹ * b⁻¹)).val.trace ≠ 2) :
    ∃ Φ : Mat ≃ₐ[k] Mat,
      (∀ X, (Φ X).trace = X.trace) ∧
      ∀ g : Γ, ∃ s : kˣ, (s = 1 ∨ s = -1) ∧ (ρ₂ g).val = (s : k) • Φ (ρ₁ g).val := by
  have h2 : ∀ x : k, 2 * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have htrip := RankTwoTrace.triple_trace_eq_of_sq_eq (sl2Trace ρ₁) (sl2Trace ρ₂) h2
    (sl2Trace_twiceDet ρ₁) (sl2Trace_twiceDet ρ₂) hsq
  have hcomm_eq := RankTwoTrace.commutator_trace_eq_of_sq_eq (sl2Trace ρ₁) (sl2Trace ρ₂) h2
    (sl2Trace_twiceDet ρ₁) (sl2Trace_twiceDet ρ₂) hsq a b
  have ex_sign (g : Γ) : ∃ s : kˣ, (s = 1 ∨ s = -1) ∧
      (ρ₂ g).val.trace = (s : k) * (ρ₁ g).val.trace := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq g).symm with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  obtain ⟨sa, hsa_pm, hsa⟩ := ex_sign a
  obtain ⟨sb, hsb_pm, hsb⟩ := ex_sign b
  have hsa2 : (sa : k) ^ 2 = 1 := by rcases hsa_pm with rfl | rfl <;> norm_num
  have hsb2 : (sb : k) ^ 2 = 1 := by rcases hsb_pm with rfl | rfl <;> norm_num
  have hsab : (ρ₂ (a * b)).val.trace = (sa : k) * (sb : k) * (ρ₁ (a * b)).val.trace := by
    have ht := htrip a b
    simp only [sl2Trace_trace, hsa, hsb] at ht
    have hmul0 : (ρ₁ a).val.trace * (ρ₁ b).val.trace ≠ 0 := mul_ne_zero ha hb
    have h0 : (ρ₁ a).val.trace * (ρ₁ b).val.trace *
        ((ρ₂ (a * b)).val.trace - (sa : k) * (sb : k) * (ρ₁ (a * b)).val.trace) = 0 := by
      linear_combination -(sa : k) * (sb : k) * ht -
        ((ρ₁ a).val.trace * (ρ₁ b).val.trace * (ρ₂ (a * b)).val.trace) *
          ((sb : k) ^ 2 * hsa2 + hsb2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hmul0)
  let A₁' : SL₂ := ⟨(sa : k) • (ρ₁ a).val, by simp [hsa2]⟩
  let B₁' : SL₂ := ⟨(sb : k) • (ρ₁ b).val, by simp [hsb2]⟩
  have hA' : A₁'.val.trace = (ρ₂ a).val.trace := by
    change ((sa : k) • (ρ₁ a).val).trace = _; rw [Matrix.trace_smul, smul_eq_mul, hsa]
  have hB' : B₁'.val.trace = (ρ₂ b).val.trace := by
    change ((sb : k) • (ρ₁ b).val).trace = _; rw [Matrix.trace_smul, smul_eq_mul, hsb]
  have hAB' : (A₁' * B₁').val.trace = (ρ₂ (a * b)).val.trace := by
    change (((sa : k) • (ρ₁ a).val) * ((sb : k) • (ρ₁ b).val)).trace = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, hsab]
  have hcomm1' : (A₁' * B₁' * A₁'⁻¹ * B₁'⁻¹).val.trace ≠ 2 := by
    have ha_inv : A₁'⁻¹.val = (sa : k) • (ρ₁ a⁻¹).val := by
      ext i j
      have h1 : A₁'⁻¹.val i j = Matrix.adjugate ((sa : k) • (ρ₁ a).val) i j := rfl
      have h2' : (ρ₁ a⁻¹).val i j = Matrix.adjugate (ρ₁ a).val i j := by
        rw [map_inv, Matrix.SpecialLinearGroup.coe_inv]
      rw [h1, Matrix.smul_apply, smul_eq_mul, h2']
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    have hb_inv : B₁'⁻¹.val = (sb : k) • (ρ₁ b⁻¹).val := by
      ext i j
      have h1 : B₁'⁻¹.val i j = Matrix.adjugate ((sb : k) • (ρ₁ b).val) i j := rfl
      have h2' : (ρ₁ b⁻¹).val i j = Matrix.adjugate (ρ₁ b).val i j := by
        rw [map_inv, Matrix.SpecialLinearGroup.coe_inv]
      rw [h1, Matrix.smul_apply, smul_eq_mul, h2']
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    have hcm : (A₁' * B₁' * A₁'⁻¹ * B₁'⁻¹).val = (ρ₁ (a * b * a⁻¹ * b⁻¹)).val := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, ha_inv, hb_inv, map_mul]
      change (((sa : k) • (ρ₁ a).val) * ((sb : k) • (ρ₁ b).val)) *
          ((sa : k) • (ρ₁ a⁻¹).val) * ((sb : k) • (ρ₁ b⁻¹).val) = _
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : (sb : k) * ((sa : k) * ((sb : k) * (sa : k))) = 1 := by
        linear_combination (sb : k) ^ 2 * hsa2 + hsb2
      rw [h1, one_smul]
    rw [hcm]; exact hcomm
  have hcomm2 : (ρ₂ a * ρ₂ b * (ρ₂ a)⁻¹ * (ρ₂ b)⁻¹).val.trace ≠ 2 := by
    have hmap : ρ₂ a * ρ₂ b * (ρ₂ a)⁻¹ * (ρ₂ b)⁻¹ = ρ₂ (a * b * a⁻¹ * b⁻¹) := by
      simp [map_mul, map_inv]
    rw [hmap]
    change (sl2Trace ρ₂).trace (a * b * a⁻¹ * b⁻¹) ≠ 2
    rw [← hcomm_eq]
    exact hcomm
  obtain ⟨Φ, hΦA, hΦB, hΦtr⟩ := sl2_exists_algEquiv_of_traces hA' hB'
    (by simpa [map_mul] using hAB') hcomm1' hcomm2
  have hΦa : Φ (ρ₁ a).val = (sa : k) • (ρ₂ a).val := by
    have h1 : (sa : k) • Φ (ρ₁ a).val = (ρ₂ a).val := by rw [← map_smul]; exact hΦA
    calc Φ (ρ₁ a).val = ((sa : k) * (sa : k)) • Φ (ρ₁ a).val := by rw [← sq, hsa2, one_smul]
      _ = (sa : k) • ((sa : k) • Φ (ρ₁ a).val) := by rw [mul_smul]
      _ = (sa : k) • (ρ₂ a).val := by rw [h1]
  have hΦb : Φ (ρ₁ b).val = (sb : k) • (ρ₂ b).val := by
    have h1 : (sb : k) • Φ (ρ₁ b).val = (ρ₂ b).val := by rw [← map_smul]; exact hΦB
    calc Φ (ρ₁ b).val = ((sb : k) * (sb : k)) • Φ (ρ₁ b).val := by rw [← sq, hsb2, one_smul]
      _ = (sb : k) • ((sb : k) • Φ (ρ₁ b).val) := by rw [mul_smul]
      _ = (sb : k) • (ρ₂ b).val := by rw [h1]
  have hΦab : Φ (ρ₁ (a * b)).val = ((sa : k) * (sb : k)) • (ρ₂ (a * b)).val := by
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, map_mul, hΦa, hΦb, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul]
  have htr_match (g x : Γ) (s sx : kˣ) (hs2 : (s : k) ^ 2 = 1) (hsx2 : (sx : k) ^ 2 = 1)
      (hg : (ρ₁ g).val.trace ≠ 0) (hx : (ρ₁ x).val.trace ≠ 0)
      (hsg : (ρ₂ g).val.trace = (s : k) * (ρ₁ g).val.trace)
      (hsx : (ρ₂ x).val.trace = (sx : k) * (ρ₁ x).val.trace)
      (hΦx : Φ (ρ₁ x).val = (sx : k) • (ρ₂ x).val) :
      (((ρ₂ g).val - (s : k) • Φ (ρ₁ g).val) * (ρ₂ x).val).trace = 0 := by
    have ht := htrip g x
    simp only [sl2Trace_trace, hsg, hsx, map_mul, Matrix.SpecialLinearGroup.coe_mul] at ht
    have hmul0 : (ρ₁ g).val.trace * (ρ₁ x).val.trace ≠ 0 := mul_ne_zero hg hx
    have htr_gx : ((ρ₂ g).val * (ρ₂ x).val).trace =
        (s : k) * (sx : k) * ((ρ₁ g).val * (ρ₁ x).val).trace := by
      have h0 : (ρ₁ g).val.trace * (ρ₁ x).val.trace *
          (((ρ₂ g).val * (ρ₂ x).val).trace -
            (s : k) * (sx : k) * ((ρ₁ g).val * (ρ₁ x).val).trace) = 0 := by
        linear_combination -(s : k) * (sx : k) * ht -
          ((ρ₁ g).val.trace * (ρ₁ x).val.trace * ((ρ₂ g).val * (ρ₂ x).val).trace) *
            ((sx : k) ^ 2 * hs2 + hsx2)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hmul0)
    have htr_Φ : (Φ (ρ₁ g).val * (ρ₂ x).val).trace =
        (sx : k) * ((ρ₁ g).val * (ρ₁ x).val).trace := by
      have h1 : (sx : k) • (Φ (ρ₁ g).val * (ρ₂ x).val) = Φ ((ρ₁ g).val * (ρ₁ x).val) := by
        rw [map_mul, hΦx, Matrix.mul_smul]
      have h2' := congrArg Matrix.trace h1
      rw [Matrix.trace_smul, smul_eq_mul, hΦtr] at h2'
      linear_combination (sx : k) * h2' - (Φ (ρ₁ g).val * (ρ₂ x).val).trace * hsx2
    rw [sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_gx, htr_Φ]
    ring
  have hmatch_nz : ∀ g : Γ, (ρ₁ g).val.trace ≠ 0 →
      ∃ s : kˣ, (s = 1 ∨ s = -1) ∧ (ρ₂ g).val = (s : k) • Φ (ρ₁ g).val := by
    intro g hg
    obtain ⟨s, hs_pm, hs⟩ := ex_sign g
    have hs2 : (s : k) ^ 2 = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
    refine ⟨s, hs_pm, sub_eq_zero.mp (sl2_eq_zero_of_traces_zero hcomm2 ?_ ?_ ?_ ?_)⟩
    · rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hΦtr, hs, sub_self]
    · exact htr_match g a s sa hs2 hsa2 hg ha hs hsa hΦa
    · exact htr_match g b s sb hs2 hsb2 hg hb hs hsb hΦb
    · have hsab2 : ((sa * sb : kˣ) : k) ^ 2 = 1 := by
        rw [Units.val_mul]; linear_combination (sb : k) ^ 2 * hsa2 + hsb2
      simpa only [map_mul, Matrix.SpecialLinearGroup.coe_mul] using
        htr_match g (a * b) s (sa * sb) hs2 hsab2 hg hab hs
          (by simpa [Units.val_mul] using hsab) (by simpa [Units.val_mul] using hΦab)
  refine ⟨Φ, hΦtr, fun g => ?_⟩
  by_cases hg : (ρ₁ g).val.trace ≠ 0
  · exact hmatch_nz g hg
  · have hne : (ρ₁ g).val ≠ 0 := by
      intro h0
      have hd := (ρ₁ g).det_coe
      rw [h0, Matrix.det_zero] at hd
      exact zero_ne_one hd
    have hcomm1 : (ρ₁ a * ρ₁ b * (ρ₁ a)⁻¹ * (ρ₁ b)⁻¹).val.trace ≠ 2 := by
      have hmap : ρ₁ a * ρ₁ b * (ρ₁ a)⁻¹ * (ρ₁ b)⁻¹ = ρ₁ (a * b * a⁻¹ * b⁻¹) := by
        simp [map_mul, map_inv]
      rwa [hmap]
    have hnotall : ¬ (((ρ₁ g).val.trace = 0) ∧ ((ρ₁ g).val * (ρ₁ a).val).trace = 0 ∧
        ((ρ₁ g).val * (ρ₁ b).val).trace = 0 ∧ ((ρ₁ g).val * (ρ₁ a * ρ₁ b).val).trace = 0) :=
      fun h => hne (sl2_eq_zero_of_traces_zero hcomm1 h.1 h.2.1 h.2.2.1 h.2.2.2)
    push Not at hnotall
    have hga_or := hnotall (not_not.mp hg)
    have cancel_right (x : Γ) (sx : kˣ) (hsx_pm : sx = 1 ∨ sx = -1)
        (hΦx : Φ (ρ₁ x).val = (sx : k) • (ρ₂ x).val)
        (hgz : (ρ₁ (g * x)).val.trace ≠ 0) :
        ∃ s : kˣ, (s = 1 ∨ s = -1) ∧ (ρ₂ g).val = (s : k) • Φ (ρ₁ g).val := by
      obtain ⟨t, ht_pm, ht⟩ := hmatch_nz (g * x) hgz
      refine ⟨t * sx, ?_, ?_⟩
      · rcases ht_pm with rfl | rfl <;> rcases hsx_pm with rfl | rfl <;> simp
      · have heq : (ρ₂ g).val * (ρ₂ x).val =
            ((t * sx : kˣ) : k) • Φ (ρ₁ g).val * (ρ₂ x).val := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, ht, map_mul,
            Matrix.SpecialLinearGroup.coe_mul, map_mul, hΦx, Matrix.mul_smul, smul_smul,
            Matrix.smul_mul, Units.val_mul]
        have hinv : (ρ₂ x).val * (ρ₂ x⁻¹).val = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
            Matrix.SpecialLinearGroup.coe_one]
        calc (ρ₂ g).val = (ρ₂ g).val * ((ρ₂ x).val * (ρ₂ x⁻¹).val) := by rw [hinv, mul_one]
          _ = ((ρ₂ g).val * (ρ₂ x).val) * (ρ₂ x⁻¹).val := by rw [mul_assoc]
          _ = (((t * sx : kˣ) : k) • Φ (ρ₁ g).val * (ρ₂ x).val) * (ρ₂ x⁻¹).val := by rw [heq]
          _ = ((t * sx : kˣ) : k) • Φ (ρ₁ g).val := by rw [mul_assoc, hinv, mul_one]
    by_cases h1 : ((ρ₁ g).val * (ρ₁ a).val).trace ≠ 0
    · exact cancel_right a sa hsa_pm hΦa (by simpa [map_mul] using h1)
    · by_cases h2' : ((ρ₁ g).val * (ρ₁ b).val).trace ≠ 0
      · exact cancel_right b sb hsb_pm hΦb (by simpa [map_mul] using h2')
      · have h3 := hga_or (not_not.mp h1) (not_not.mp h2')
        have hsab_pm : sa * sb = 1 ∨ sa * sb = -1 := by
          rcases hsa_pm with rfl | rfl <;> rcases hsb_pm with rfl | rfl <;> simp
        exact cancel_right (a * b) (sa * sb) hsab_pm (by simpa [Units.val_mul] using hΦab)
          (by simpa [map_mul] using h3)

private theorem exists_unique_signTwist_of_nonDihedral [CharZero k]
    (ρ₁ ρ₂ : Γ →* SL₂) (hsq : ∀ g, (ρ₁ g).val.trace ^ 2 = (ρ₂ g).val.trace ^ 2)
    {a b : Γ} (ha : (ρ₁ a).val.trace ≠ 0) (hb : (ρ₁ b).val.trace ≠ 0)
    (hab : (ρ₁ (a * b)).val.trace ≠ 0)
    (hcomm : (ρ₁ (a * b * a⁻¹ * b⁻¹)).val.trace ≠ 2) :
    ∃! ε : Γ →* kˣ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
      ∀ g, (ρ₂ g).val.trace = (ε g : k) * (ρ₁ g).val.trace := by
  obtain ⟨Φ, hΦtr, hmatch_all⟩ :=
    nonDihedral_exists_algEquiv_match ρ₁ ρ₂ hsq ha hb hab hcomm
  choose ε hε_pm hε_mat using hmatch_all
  have hΦ_ne (g : Γ) : Φ (ρ₁ g).val ≠ 0 := by
    intro h0
    have h1 : (ρ₁ g).val = 0 := Φ.injective (h0.trans (map_zero Φ).symm)
    have hd := (ρ₁ g).det_coe
    rw [h1, Matrix.det_zero] at hd
    exact zero_ne_one hd
  let εHom : Γ →* kˣ :=
    { toFun := ε
      map_one' := by
        have h1 := hε_mat 1
        simp only [map_one, Matrix.SpecialLinearGroup.coe_one] at h1
        have h0 : (ε 1 : k) - 1 = 0 := by
          have := congrFun (congrFun h1 0) 0
          simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at this
          linear_combination -this
        exact Units.ext (sub_eq_zero.mp h0)
      map_mul' := fun x y => by
        have hxy := hε_mat (x * y)
        rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          map_mul, hε_mat x, hε_mat y, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hxy
        have h0 : ((ε (x * y) : k) - (ε x : k) * (ε y : k)) •
            (Φ (ρ₁ x).val * Φ (ρ₁ y).val) = 0 := by
          rw [sub_smul, ← hxy, sub_self]
        have hne : Φ (ρ₁ x).val * Φ (ρ₁ y).val ≠ 0 := by
          rw [← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul]
          exact hΦ_ne (x * y)
        exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)) }
  refine ⟨εHom, ⟨hε_pm, fun g => ?_⟩, ?_⟩
  · change (ρ₂ g).val.trace = (ε g : k) * (ρ₁ g).val.trace
    rw [hε_mat g, Matrix.trace_smul, smul_eq_mul, hΦtr]
  · intro η ⟨_, hη_tr⟩
    ext g
    have hdiff (x : Γ) (hx : (ρ₁ x).val.trace ≠ 0) : η x = εHom x := by
      have h1 : ((η x : k) - (εHom x : k)) * (ρ₁ x).val.trace = 0 := by
        have h2' : (ρ₂ x).val.trace = (εHom x : k) * (ρ₁ x).val.trace := by
          change (ρ₂ x).val.trace = (ε x : k) * (ρ₁ x).val.trace
          rw [hε_mat x, Matrix.trace_smul, smul_eq_mul, hΦtr]
        linear_combination -(hη_tr x) + h2'
      exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hx))
    have hηa : η a = εHom a := hdiff a ha
    have hηb : η b = εHom b := hdiff b hb
    by_contra hne
    have hratio (x : Γ) (hx : x = 1 ∨ x = a ∨ x = b ∨ x = a * b) : η (g * x) ≠ εHom (g * x) := by
      have hηx : η x = εHom x := by
        rcases hx with rfl | rfl | rfl | rfl
        · simp
        · exact hηa
        · exact hηb
        · rw [map_mul, map_mul, hηa, hηb]
      intro heq
      rw [map_mul, map_mul, hηx] at heq
      exact hne (congrArg Units.val (mul_right_cancel heq))
    have htr0 (x : Γ) (hx : x = 1 ∨ x = a ∨ x = b ∨ x = a * b) : (ρ₁ (g * x)).val.trace = 0 := by
      by_contra hnz
      exact hratio x hx (hdiff (g * x) hnz)
    have hcomm1 : (ρ₁ a * ρ₁ b * (ρ₁ a)⁻¹ * (ρ₁ b)⁻¹).val.trace ≠ 2 := by
      have hmap : ρ₁ a * ρ₁ b * (ρ₁ a)⁻¹ * (ρ₁ b)⁻¹ = ρ₁ (a * b * a⁻¹ * b⁻¹) := by
        simp [map_mul, map_inv]
      rwa [hmap]
    have hzero : (ρ₁ g).val = 0 := sl2_eq_zero_of_traces_zero hcomm1
      (by simpa using htr0 1 (Or.inl rfl))
      (by simpa [map_mul] using htr0 a (Or.inr (Or.inl rfl)))
      (by simpa [map_mul] using htr0 b (Or.inr (Or.inr (Or.inl rfl))))
      (by simpa [map_mul] using htr0 (a * b) (Or.inr (Or.inr (Or.inr rfl))))
    have hd := (ρ₁ g).det_coe
    rw [hzero, Matrix.det_zero] at hd
    exact zero_ne_one hd

/-- Union of two subgroups cannot cover a group unless one of them is the whole group. -/
private theorem eq_top_or_eq_top_of_mem_or_mem {G : Type*} [Group G] (H₁ H₂ : Subgroup G)
    (h : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂) : H₁ = ⊤ ∨ H₂ = ⊤ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hex1 : ∃ x : G, x ∉ H₁ := by
    by_contra hall; push Not at hall; exact h1 (eq_top_iff.mpr fun x _ => hall x)
  have hex2 : ∃ y : G, y ∉ H₂ := by
    by_contra hall; push Not at hall; exact h2 (eq_top_iff.mpr fun y _ => hall y)
  obtain ⟨x, hx1⟩ := hex1
  obtain ⟨y, hy2⟩ := hex2
  have hx2 : x ∈ H₂ := (h x).resolve_left hx1
  have hy1 : y ∈ H₁ := (h y).resolve_right hy2
  rcases h (x * y) with hxy1 | hxy2
  · exact hx1 (by simpa using H₁.mul_mem hxy1 (H₁.inv_mem hy1))
  · exact hy2 (by simpa using H₂.mul_mem (H₂.inv_mem hx2) hxy2)

/-- Conjugating an `SL₂(k)` representation by an invertible `2×2` matrix preserves traces. -/
private def conjSL2 (P : Matrix.GeneralLinearGroup (Fin 2) k) (ρ : Γ →* SL₂) : Γ →* SL₂ where
  toFun g := ⟨P.val * (ρ g).val * (P⁻¹).val, by
    rw [Matrix.det_mul, Matrix.det_mul, (ρ g).det_coe, mul_one, ← Matrix.det_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    have hP : (P⁻¹).val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc P.val * ((ρ a).val * (ρ b).val) * (P⁻¹).val
        = P.val * (ρ a).val * ((P⁻¹).val * P.val) * (ρ b).val * (P⁻¹).val := by
          rw [hP, mul_one]; simp only [mul_assoc]
      _ = (P.val * (ρ a).val * (P⁻¹).val) * (P.val * (ρ b).val * (P⁻¹).val) := by
          simp only [mul_assoc])

private theorem conjSL2_trace (P : Matrix.GeneralLinearGroup (Fin 2) k) (ρ : Γ →* SL₂) (g : Γ) :
    (conjSL2 P ρ g).val.trace = (ρ g).val.trace := by
  change (P.val * (ρ g).val * (P⁻¹).val).trace = (ρ g).val.trace
  rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem exists_diag_trace_of_upper (ρ : Γ →* SL₂)
    (P : Matrix.GeneralLinearGroup (Fin 2) k)
    (hU : ∀ a : Γ, (ρ a).val.trace ≠ 0 → (conjSL2 P ρ a).val 1 0 = 0) :
    let N := Subgroup.closure {g : Γ | (ρ g).val.trace ≠ 0}
    ∃ χ : N →* kˣ, ∀ h : N, (ρ h.val).val.trace = (χ h : k) + ((χ h)⁻¹ : k) := by
  intro N
  let ρ' := conjSL2 P ρ
  let U : Subgroup Γ :=
    { carrier := {g | (ρ' g).val 1 0 = 0}
      one_mem' := by simp [ρ']
      mul_mem' := fun {a b} ha hb => by
        change (ρ' (a * b)).val 1 0 = 0
        rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
        ring
      inv_mem' := fun {a} ha => by
        change (ρ' a⁻¹).val 1 0 = 0
        rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero]
        exact ha }
  have hNU : N ≤ U := by
    rw [Subgroup.closure_le]
    intro a ha
    exact hU a ha
  have hdet (h : N) : (ρ' h.val).val 0 0 * (ρ' h.val).val 1 1 = 1 := by
    have hd := sl2_det_entries (ρ' h.val)
    have h10 : (ρ' h.val).val 1 0 = 0 := hNU h.property
    rw [h10, mul_zero, sub_zero] at hd
    exact hd
  let χ : N →* kˣ :=
    { toFun := fun h => Units.mk ((ρ' h.val).val 0 0) ((ρ' h.val).val 1 1)
        (hdet h) (by rw [mul_comm]; exact hdet h)
      map_one' := Units.ext (by simp [ρ'])
      map_mul' := fun a b => Units.ext (by
        change (ρ' (a.val * b.val)).val 0 0 = (ρ' a.val).val 0 0 * (ρ' b.val).val 0 0
        rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          hNU b.property]
        ring) }
  refine ⟨χ, fun h => ?_⟩
  rw [← conjSL2_trace P ρ h.val, Matrix.trace_fin_two, ← Units.val_inv_eq_inv_val]
  rfl

private theorem exists_diag_trace_of_lower (ρ : Γ →* SL₂)
    (P : Matrix.GeneralLinearGroup (Fin 2) k)
    (hL : ∀ a : Γ, (ρ a).val.trace ≠ 0 → (conjSL2 P ρ a).val 0 1 = 0) :
    let N := Subgroup.closure {g : Γ | (ρ g).val.trace ≠ 0}
    ∃ χ : N →* kˣ, ∀ h : N, (ρ h.val).val.trace = (χ h : k) + ((χ h)⁻¹ : k) := by
  let J : Matrix.GeneralLinearGroup (Fin 2) k :=
    Units.mk !![(0 : k), 1; 1, 0] !![(0 : k), 1; 1, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  apply exists_diag_trace_of_upper ρ (J * P)
  intro a ha
  have h01 := hL a ha
  have hcalc : (conjSL2 (J * P) ρ a).val 1 0 = (conjSL2 P ρ a).val 0 1 := by
    change ((J * P).val * (ρ a).val * ((J * P)⁻¹).val) 1 0 =
      (P.val * (ρ a).val * (P⁻¹).val) 0 1
    have hJP : (J * P).val * (ρ a).val * ((J * P)⁻¹).val =
        J.val * (P.val * (ρ a).val * (P⁻¹).val) * (J⁻¹).val := by
      simp only [Units.val_mul, _root_.mul_inv_rev, mul_assoc]
    rw [hJP]
    simp [J, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hcalc, h01]

private theorem exists_diag_trace_of_diag_elem [CharZero k] (ρ : Γ →* SL₂)
    (hcomm : ∀ a b : Γ, (ρ a).val.trace ≠ 0 → (ρ b).val.trace ≠ 0 →
      (ρ (a * b * a⁻¹ * b⁻¹)).val.trace = 2)
    (P_gl : Matrix.GeneralLinearGroup (Fin 2) k) {a : Γ} {l : k}
    (ha_tr : (ρ a).val.trace ≠ 0) (hl0 : l ≠ 0) (hll : l ≠ l⁻¹)
    (hA' : (conjSL2 P_gl ρ a).val = !![l, 0; 0, l⁻¹]) :
    let N := Subgroup.closure {g : Γ | (ρ g).val.trace ≠ 0}
    ∃ χ : N →* kˣ, ∀ h : N, (ρ h.val).val.trace = (χ h : k) + ((χ h)⁻¹ : k) := by
  have hAi : (conjSL2 P_gl ρ a⁻¹).val = !![l⁻¹, 0; 0, l] := by
    rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, hA', Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hqr_zero : ∀ b : Γ, (ρ b).val.trace ≠ 0 →
      (conjSL2 P_gl ρ b).val 0 1 * (conjSL2 P_gl ρ b).val 1 0 = 0 := by
    intro b hb
    let B' := (conjSL2 P_gl ρ b).val
    have htr2 : (conjSL2 P_gl ρ (a * b * a⁻¹ * b⁻¹)).val.trace = 2 := by
      rw [conjSL2_trace]; exact hcomm a b ha_tr hb
    have hBi : (conjSL2 P_gl ρ b⁻¹).val = Matrix.adjugate B' := by
      rw [map_inv, Matrix.SpecialLinearGroup.coe_inv]
    have hcm : (conjSL2 P_gl ρ (a * b * a⁻¹ * b⁻¹)).val =
        !![l, 0; 0, l⁻¹] * B' * !![l⁻¹, 0; 0, l] * Matrix.adjugate B' := by
      simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, hA', hAi, hBi, B']
    have hdetB := sl2_det_entries (conjSL2 P_gl ρ b)
    have hll1 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
    have hprod : (l - l⁻¹) ^ 2 * (B' 0 1 * B' 1 0) = 0 := by
      rw [hcm] at htr2
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.adjugate_fin_two,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at htr2
      linear_combination -htr2 + 2 * hdetB + 2 * (B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0) * hll1
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hll))
  by_cases hallU : ∀ b : Γ, (ρ b).val.trace ≠ 0 → (conjSL2 P_gl ρ b).val 1 0 = 0
  · exact exists_diag_trace_of_upper ρ P_gl hallU
  · apply exists_diag_trace_of_lower ρ P_gl
    intro b2 hb2
    by_contra hb2_01
    push Not at hallU
    obtain ⟨b1, hb1_tr, hb1_10⟩ := hallU
    have hb1_01 : (conjSL2 P_gl ρ b1).val 0 1 = 0 :=
      (mul_eq_zero.mp (hqr_zero b1 hb1_tr)).resolve_right hb1_10
    have hb2_10 : (conjSL2 P_gl ρ b2).val 1 0 = 0 :=
      (mul_eq_zero.mp (hqr_zero b2 hb2)).resolve_left hb2_01
    have hsum : (ρ (a * b2)).val.trace + (ρ (a⁻¹ * b2)).val.trace =
        (ρ a).val.trace * (ρ b2).val.trace := by
      have h2 : ∀ x : k, 2 * x = 0 → x = 0 := fun x hx =>
        (mul_eq_zero.mp hx).resolve_left (by norm_num)
      have ht := (sl2Trace ρ).trace_mul_add_trace_mul_inv h2 (sl2Trace_twiceDet ρ) b2 a
      rw [(sl2Trace ρ).cyclic b2 a, (sl2Trace ρ).cyclic b2 a⁻¹] at ht
      simpa [sl2Trace_trace, mul_comm] using ht
    have hor : (ρ (a * b2)).val.trace ≠ 0 ∨ (ρ (a⁻¹ * b2)).val.trace ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2, add_zero] at hsum
      exact mul_ne_zero ha_tr hb2 hsum.symm
    have hkey (x : Γ) (hx_tr : (ρ x).val.trace ≠ 0)
        (hx_10 : (conjSL2 P_gl ρ x).val 1 0 = 0)
        (hx_01 : (conjSL2 P_gl ρ x).val 0 1 ≠ 0) :
        (conjSL2 P_gl ρ x).val 0 1 * (conjSL2 P_gl ρ b1).val 1 0 +
          ((conjSL2 P_gl ρ x).val 0 0 - (conjSL2 P_gl ρ x).val 1 1) *
          ((conjSL2 P_gl ρ b1).val 0 0 - (conjSL2 P_gl ρ b1).val 1 1) = 0 := by
      let X := (conjSL2 P_gl ρ x).val
      let Y := (conjSL2 P_gl ρ b1).val
      have htr2 : (conjSL2 P_gl ρ (x * b1 * x⁻¹ * b1⁻¹)).val.trace = 2 := by
        rw [conjSL2_trace]; exact hcomm x b1 hx_tr hb1_tr
      have hdetX : X 0 0 * X 1 1 = 1 := by
        have hd := sl2_det_entries (conjSL2 P_gl ρ x)
        rw [hx_10, mul_zero, sub_zero] at hd
        exact hd
      have hdetY : Y 0 0 * Y 1 1 = 1 := by
        have hd := sl2_det_entries (conjSL2 P_gl ρ b1)
        rw [hb1_01, zero_mul, sub_zero] at hd
        exact hd
      have hcm : (conjSL2 P_gl ρ (x * b1 * x⁻¹ * b1⁻¹)).val =
          X * Y * Matrix.adjugate X * Matrix.adjugate Y := by
        simp only [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_inv, X, Y]
      have hX10 : X 1 0 = 0 := hx_10
      have hY01 : Y 0 1 = 0 := hb1_01
      rw [hcm] at htr2
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.adjugate_fin_two,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hX10, hY01] at htr2
      have hfact : (X 0 1 * Y 1 0) *
          (X 0 1 * Y 1 0 + (X 0 0 - X 1 1) * (Y 0 0 - Y 1 1)) = 0 := by
        linear_combination htr2 - 2 * (X 0 0 * X 1 1) * hdetY - 2 * hdetX
      exact (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hx_01 hb1_10)
    have heq0 := hkey b2 hb2 hb2_10 hb2_01
    have hq_ne : (conjSL2 P_gl ρ b2).val 0 1 * (conjSL2 P_gl ρ b1).val 1 0 ≠ 0 :=
      mul_ne_zero hb2_01 hb1_10
    have hp1_ne : (conjSL2 P_gl ρ b1).val 0 0 - (conjSL2 P_gl ρ b1).val 1 1 ≠ 0 := by
      intro h0; rw [h0, mul_zero, add_zero] at heq0; exact hq_ne heq0
    have hp2_11 : (conjSL2 P_gl ρ b2).val 1 1 ≠ 0 := by
      intro h0
      have hd := sl2_det_entries (conjSL2 P_gl ρ b2)
      rw [h0, hb2_10, mul_zero, mul_zero, sub_zero] at hd
      exact zero_ne_one hd
    have hmul_diag (u v : k) (g : Γ) (hg : (conjSL2 P_gl ρ g).val = !![u, 0; 0, v]) :
        (conjSL2 P_gl ρ (g * b2)).val 1 0 = 0 ∧
        (conjSL2 P_gl ρ (g * b2)).val 0 1 = u * (conjSL2 P_gl ρ b2).val 0 1 ∧
        (conjSL2 P_gl ρ (g * b2)).val 0 0 = u * (conjSL2 P_gl ρ b2).val 0 0 ∧
        (conjSL2 P_gl ρ (g * b2)).val 1 1 = v * (conjSL2 P_gl ρ b2).val 1 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [map_mul, Matrix.SpecialLinearGroup.coe_mul, hg, Matrix.mul_apply,
          Fin.sum_univ_two, hb2_10]
    rcases hor with hab2 | haib2
    · obtain ⟨h10, h01, h00, h11⟩ := hmul_diag l l⁻¹ a hA'
      have heq1 := hkey (a * b2) hab2 h10 (by rw [h01]; exact mul_ne_zero hl0 hb2_01)
      rw [h01, h00, h11] at heq1
      have hfin : (l - l⁻¹) * (conjSL2 P_gl ρ b2).val 1 1 *
          ((conjSL2 P_gl ρ b1).val 0 0 - (conjSL2 P_gl ρ b1).val 1 1) = 0 := by
        linear_combination heq1 - l * heq0
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hll) hp2_11) hp1_ne hfin
    · obtain ⟨h10, h01, h00, h11⟩ := hmul_diag l⁻¹ l a⁻¹ hAi
      have heq1 := hkey (a⁻¹ * b2) haib2 h10
        (by rw [h01]; exact mul_ne_zero (inv_ne_zero hl0) hb2_01)
      rw [h01, h00, h11] at heq1
      have hfin : (l⁻¹ - l) * (conjSL2 P_gl ρ b2).val 1 1 *
          ((conjSL2 P_gl ρ b1).val 0 0 - (conjSL2 P_gl ρ b1).val 1 1) = 0 := by
        linear_combination heq1 - l⁻¹ * heq0
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hll.symm) hp2_11) hp1_ne hfin

/-- If every commutator of nonzero-trace elements in `ρ : Γ →* SL₂(k)` has trace `2`, then on the
subgroup `N` generated by nonzero-trace elements, `ρ` has a diagonal character `χ + χ⁻¹`. -/
private theorem exists_diag_trace_of_commutator_trace_two_on_support [CharZero k] [IsAlgClosed k]
    (ρ : Γ →* SL₂)
    (hcomm : ∀ a b : Γ, (ρ a).val.trace ≠ 0 → (ρ b).val.trace ≠ 0 →
      (ρ (a * b * a⁻¹ * b⁻¹)).val.trace = 2) :
    let N := Subgroup.closure {g : Γ | (ρ g).val.trace ≠ 0}
    ∃ χ : N →* kˣ, ∀ h : N, (ρ h.val).val.trace = (χ h : k) + ((χ h)⁻¹ : k) := by
  by_cases hscal : ∀ a : Γ, (ρ a).val.trace ≠ 0 → (ρ a).val 1 0 = 0
  · exact exists_diag_trace_of_upper ρ 1 (fun a ha => by
      have h1 : (conjSL2 1 ρ a).val = (ρ a).val := by
        change (1 : Mat) * (ρ a).val * (1 : Mat) = (ρ a).val
        rw [one_mul, mul_one]
      rw [h1]
      exact hscal a ha)
  push Not at hscal
  obtain ⟨a, ha_tr, ha10⟩ := hscal
  let A := (ρ a).val
  have hpoly : Polynomial.degree (Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + 1 :
      Polynomial k) ≠ 0 := by
    have hmon : (Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + 1 :
        Polynomial k).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hmon; norm_num at hmon), hmon]
    decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root _ hpoly
  have hl_eq : l ^ 2 - A.trace * l + 1 = 0 := by
    simpa [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using hl
  have hl0 : l ≠ 0 := by
    intro h0; rw [h0] at hl_eq; norm_num at hl_eq
  have hl_tr : A.trace = l + l⁻¹ := by
    apply mul_right_cancel₀ hl0
    have hll1 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
    linear_combination -hl_eq - hll1
  have hdet_l : (A 0 0 - l) * (A 1 1 - l) - A 0 1 * A 1 0 = 0 := by
    have hd := sl2_det_entries (ρ a)
    have ht : A 0 0 + A 1 1 = A.trace := (Matrix.trace_fin_two A).symm
    linear_combination hd + hl_eq - l * ht
  by_cases hll : l = l⁻¹
  · have hl2 : l ^ 2 = 1 := by
      calc l ^ 2 = l * l := sq l
        _ = l * l⁻¹ := by rw [← hll]
        _ = 1 := mul_inv_cancel₀ hl0
    let Q : Mat := !![A 1 1 - l, 1; -A 1 0, 0]
    have hQdet : Q.det = A 1 0 := by simp [Q, Matrix.det_fin_two]
    have hQne : Q.det ≠ 0 := by rw [hQdet]; exact ha10
    let P_gl : Matrix.GeneralLinearGroup (Fin 2) k :=
      (Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQne)⁻¹
    have hAQ : A * Q = Q * !![l, -1; 0, l] := by
      have ht : A 0 0 + A 1 1 = 2 * l := by
        have := Matrix.trace_fin_two A
        rw [← this, hl_tr, ← hll]; ring
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet_l
      · linear_combination ht
      · ring
    have hA' : (conjSL2 P_gl ρ a).val = !![l, -1; 0, l] := by
      have hPQ : P_gl.val * Q = 1 := by
        change ((Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQne :
          Matrix.GeneralLinearGroup (Fin 2) k)⁻¹).val *
          (Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQne :
            Matrix.GeneralLinearGroup (Fin 2) k).val = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hQinv : (P_gl⁻¹).val = Q := by simp [P_gl]
      change P_gl.val * A * (P_gl⁻¹).val = !![l, -1; 0, l]
      rw [hQinv, Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hPQ, one_mul]
    apply exists_diag_trace_of_upper ρ P_gl
    intro b hb
    let B' := (conjSL2 P_gl ρ b).val
    have htr2 : (conjSL2 P_gl ρ (a * b * a⁻¹ * b⁻¹)).val.trace = 2 := by
      rw [conjSL2_trace]; exact hcomm a b ha_tr hb
    have hcm : (conjSL2 P_gl ρ (a * b * a⁻¹ * b⁻¹)).val =
        !![l, -1; 0, l] * B' * !![l, 1; 0, l] * Matrix.adjugate B' := by
      have hAi : (conjSL2 P_gl ρ a⁻¹).val = !![l, 1; 0, l] := by
        rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, hA', Matrix.adjugate_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hBi : (conjSL2 P_gl ρ b⁻¹).val = Matrix.adjugate B' := by
        rw [map_inv, Matrix.SpecialLinearGroup.coe_inv]
      simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, hA', hAi, hBi, B']
    have hdetB := sl2_det_entries (conjSL2 P_gl ρ b)
    have hr2 : (B' 1 0) ^ 2 = 0 := by
      rw [hcm] at htr2
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.adjugate_fin_two,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at htr2
      linear_combination htr2 - 2 * hdetB - 2 * (B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0) * hl2
    exact sq_eq_zero_iff.mp hr2
  · have hdet_li : (A 0 0 - l⁻¹) * (A 1 1 - l⁻¹) - A 0 1 * A 1 0 = 0 := by
      have hd := sl2_det_entries (ρ a)
      have ht : A 0 0 + A 1 1 = l + l⁻¹ := (Matrix.trace_fin_two A).symm.trans hl_tr
      have hll1 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
      linear_combination hd - hll1 - l⁻¹ * ht
    let Q : Mat := !![A 1 1 - l, A 1 1 - l⁻¹; -A 1 0, -A 1 0]
    have hQdet : Q.det = A 1 0 * (l - l⁻¹) := by simp [Q, Matrix.det_fin_two]; ring
    have hQne : Q.det ≠ 0 := by rw [hQdet]; exact mul_ne_zero ha10 (sub_ne_zero.mpr hll)
    let P_gl : Matrix.GeneralLinearGroup (Fin 2) k :=
      (Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQne)⁻¹
    have hAQ : A * Q = Q * !![l, 0; 0, l⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet_l
      · linear_combination hdet_li
      · ring
      · ring
    have hA' : (conjSL2 P_gl ρ a).val = !![l, 0; 0, l⁻¹] := by
      have hPQ : P_gl.val * Q = 1 := by
        change ((Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQne :
          Matrix.GeneralLinearGroup (Fin 2) k)⁻¹).val *
          (Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQne :
            Matrix.GeneralLinearGroup (Fin 2) k).val = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hQinv : (P_gl⁻¹).val = Q := by simp [P_gl]
      change P_gl.val * A * (P_gl⁻¹).val = !![l, 0; 0, l⁻¹]
      rw [hQinv, Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hPQ, one_mul]
    exact exists_diag_trace_of_diag_elem ρ hcomm P_gl ha_tr hl0 hll hA'

/-- Two diagonal `SL₂` traces with equal squares differ by a central sign character. -/
private theorem exists_signTwist_of_diag_traces {G : Type*} [Group G] (χ₁ χ₂ : G →* kˣ)
    (hsq : ∀ g : G, ((χ₁ g : k) + ((χ₁ g)⁻¹ : k)) ^ 2 = ((χ₂ g : k) + ((χ₂ g)⁻¹ : k)) ^ 2) :
    ∃ ε : G →* kˣ, (∀ g, ε g ^ 2 = 1) ∧
      ∀ g, (χ₂ g : k) + ((χ₂ g)⁻¹ : k) = (ε g : k) * ((χ₁ g : k) + ((χ₁ g)⁻¹ : k)) := by
  let H₁ : Subgroup G :=
    { carrier := {g | χ₂ g ^ 2 = χ₁ g ^ 2}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change _ = _; rw [map_mul, map_mul, mul_pow, mul_pow, ha, hb]
      inv_mem' := fun {a} ha => by
        change _ = _; rw [map_inv, map_inv, inv_pow, inv_pow, ha] }
  let H₂ : Subgroup G :=
    { carrier := {g | χ₂ g ^ 2 = (χ₁ g)⁻¹ ^ 2}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change _ = _
        rw [map_mul, map_mul, _root_.mul_inv_rev, mul_comm (χ₁ b)⁻¹, mul_pow, mul_pow, ha, hb]
      inv_mem' := fun {a} ha => by
        change _ = _
        rw [map_inv, map_inv, inv_inv, inv_pow, ha, inv_pow, inv_inv] }
  have hcov : ∀ g : G, g ∈ H₁ ∨ g ∈ H₂ := by
    intro g
    have h := hsq g
    have h1 : (χ₁ g : k) * ((χ₁ g : k)⁻¹) = 1 := mul_inv_cancel₀ (Units.ne_zero _)
    have h2 : (χ₂ g : k) * ((χ₂ g : k)⁻¹) = 1 := mul_inv_cancel₀ (Units.ne_zero _)
    have hfact : ((χ₂ g : k) ^ 2 - (χ₁ g : k) ^ 2) *
        ((χ₂ g : k) ^ 2 - ((χ₁ g : k)⁻¹) ^ 2) = 0 := by
      have hmul : (χ₂ g : k) ^ 2 * (((χ₂ g : k) + (χ₂ g : k)⁻¹) ^ 2 -
          ((χ₁ g : k) + (χ₁ g : k)⁻¹) ^ 2) =
          ((χ₂ g : k) ^ 2 - (χ₁ g : k) ^ 2) * ((χ₂ g : k) ^ 2 - ((χ₁ g : k)⁻¹) ^ 2) := by
        linear_combination 2 * (χ₂ g : k) ^ 2 * h2 - 2 * (χ₂ g : k) ^ 2 * h1 +
          ((χ₂ g : k) * (χ₂ g : k)⁻¹ + 1) * h2 - ((χ₁ g : k) * (χ₁ g : k)⁻¹ + 1) * h1
      rw [← hmul, h, sub_self, mul_zero]
    rcases mul_eq_zero.mp hfact with hL | hR
    · left
      exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp hL)
    · right
      exact Units.ext (by
        simpa [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] using sub_eq_zero.mp hR)
  rcases eq_top_or_eq_top_of_mem_or_mem H₁ H₂ hcov with htop | htop
  · refine ⟨χ₂ * χ₁⁻¹, fun g => ?_, fun g => ?_⟩
    · have hg : χ₂ g ^ 2 = χ₁ g ^ 2 := by
        have : g ∈ H₁ := by rw [htop]; trivial
        exact this
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_pow, inv_pow, hg, mul_inv_cancel]
    · have hg : (χ₂ g * (χ₁ g)⁻¹) ^ 2 = 1 := by
        have hmem : g ∈ H₁ := by rw [htop]; trivial
        rw [mul_pow, inv_pow, hmem, mul_inv_cancel]
      have hinv : (χ₂ g * (χ₁ g)⁻¹)⁻¹ = χ₂ g * (χ₁ g)⁻¹ :=
        inv_eq_of_mul_eq_one_right (by simpa [sq] using hg)
      have h2inv : (χ₂ g)⁻¹ = (χ₂ g * (χ₁ g)⁻¹) * (χ₁ g)⁻¹ := by
        calc (χ₂ g)⁻¹ = (χ₂ g)⁻¹ * (χ₁ g * (χ₁ g)⁻¹) := by rw [mul_inv_cancel, mul_one]
          _ = ((χ₂ g * (χ₁ g)⁻¹)⁻¹) * (χ₁ g)⁻¹ := by
            rw [_root_.mul_inv_rev, inv_inv, mul_left_comm, mul_assoc]
          _ = (χ₂ g * (χ₁ g)⁻¹) * (χ₁ g)⁻¹ := by rw [hinv]
      change (χ₂ g : k) + ((χ₂ g : k)⁻¹) =
        ((χ₂ g * (χ₁ g)⁻¹ : kˣ) : k) * ((χ₁ g : k) + (χ₁ g : k)⁻¹)
      have h1 : ((χ₂ g * (χ₁ g)⁻¹ : kˣ) : k) * (χ₁ g : k) = (χ₂ g : k) := by
        rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
      have h2' : ((χ₂ g * (χ₁ g)⁻¹ : kˣ) : k) * (χ₁ g : k)⁻¹ = (χ₂ g : k)⁻¹ := by
        rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← h2inv, Units.val_inv_eq_inv_val]
      rw [mul_add, h1, h2']
  · refine ⟨χ₂ * χ₁, fun g => ?_, fun g => ?_⟩
    · have hg : χ₂ g ^ 2 = (χ₁ g)⁻¹ ^ 2 := by
        have : g ∈ H₂ := by rw [htop]; trivial
        exact this
      simp only [MonoidHom.mul_apply, mul_pow, hg, inv_pow, inv_mul_cancel]
    · have hg : (χ₂ g * χ₁ g) ^ 2 = 1 := by
        have hmem : g ∈ H₂ := by rw [htop]; trivial
        rw [mul_pow, hmem, inv_pow, inv_mul_cancel]
      have hinv : (χ₂ g * χ₁ g)⁻¹ = χ₂ g * χ₁ g :=
        inv_eq_of_mul_eq_one_right (by simpa [sq] using hg)
      have h2inv : (χ₂ g)⁻¹ = (χ₂ g * χ₁ g) * χ₁ g := by
        calc (χ₂ g)⁻¹ = (χ₂ g)⁻¹ * ((χ₁ g)⁻¹ * χ₁ g) := by rw [inv_mul_cancel, mul_one]
          _ = (χ₂ g * χ₁ g)⁻¹ * χ₁ g := by rw [_root_.mul_inv_rev, mul_left_comm, mul_assoc]
          _ = (χ₂ g * χ₁ g) * χ₁ g := by rw [hinv]
      change (χ₂ g : k) + ((χ₂ g : k)⁻¹) =
        ((χ₂ g * χ₁ g : kˣ) : k) * ((χ₁ g : k) + (χ₁ g : k)⁻¹)
      have h1 : ((χ₂ g * χ₁ g : kˣ) : k) * (χ₁ g : k) = (χ₂ g : k)⁻¹ := by
        rw [← Units.val_mul, ← h2inv, Units.val_inv_eq_inv_val]
      have h2' : ((χ₂ g * χ₁ g : kˣ) : k) * (χ₁ g : k)⁻¹ = (χ₂ g : k) := by
        rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]
      rw [mul_add, h1, h2', add_comm]

/-- Any sign character `ε₀ : N →* kˣ` on a subgroup `N ≤ Γ` containing all squares `g * g`
and vanishing on all squares extends to a sign character `ε : Γ →* kˣ`. -/
private theorem extend_signHom_from_squares_le {N : Subgroup Γ} (ε₀ : N →* kˣ)
    (hε₂ : ∀ h : N, ε₀ h ^ 2 = 1) (hsq : ∀ g : Γ, g * g ∈ N)
    (hsq1 : ∀ g : Γ, ε₀ ⟨g * g, hsq g⟩ = 1) :
    ∃ ε : Γ →* kˣ, (∀ g, ε g = 1 ∨ ε g = -1) ∧ ∀ h : N, ε h.val = ε₀ h := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have z2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by fin_cases c <;> [left; right] <;> rfl
  classical
  let Q : Subgroup Γ := Subgroup.closure {x : Γ | ∃ g : Γ, x = g * g}
  have hQnorm : Q.Normal := by
    refine ⟨fun n hn g => ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      have heq : g * (y * y) * g⁻¹ = (g * y * g⁻¹) * (g * y * g⁻¹) := by group
      rw [heq]
      exact Subgroup.subset_closure ⟨g * y * g⁻¹, rfl⟩
    | one => simp
    | mul x y _ _ ihx ihy =>
      have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [this]; exact Q.mul_mem ihx ihy
    | inv x _ ihx =>
      have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [this]; exact Q.inv_mem ihx
  let _ : Q.Normal := hQnorm
  let q := QuotientGroup.mk' Q
  have hq_sq (x : Γ ⧸ Q) : x * x = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q x
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨g, rfl⟩)
  have hq_inv (x : Γ ⧸ Q) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (hq_sq x)
  have hq_comm (x y : Γ ⧸ Q) : x * y = y * x := by
    calc x * y = (x * y)⁻¹ := (hq_inv _).symm
      _ = y⁻¹ * x⁻¹ := _root_.mul_inv_rev x y
      _ = y * x := by rw [hq_inv, hq_inv]
  let _ : CommGroup (Γ ⧸ Q) := { (inferInstance : Group (Γ ⧸ Q)) with mul_comm := hq_comm }
  let V := Additive (Γ ⧸ Q)
  have hv_add (x : V) : x + x = 0 := hq_sq (Additive.toMul x)
  have units_sq1 (u : kˣ) (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
    have hv : (u : k) ^ 2 = 1 := by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
    rcases sq_eq_one_iff.mp hv with h1 | hm1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext hm1)
  let _ : Module (ZMod 2) V :=
    { smul := fun c x => if c = 0 then 0 else x
      one_smul := fun x => ite_eq_right_iff.mpr fun h => absurd h h10
      mul_smul := fun a b x => by
        change (if a * b = 0 then (0 : V) else x) =
          if a = 0 then 0 else if b = 0 then 0 else x
        rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;> simp [h10]
      smul_zero := fun a => by
        change (if a = 0 then (0 : V) else 0) = 0
        rcases z2_cases a with rfl | rfl <;> simp
      smul_add := fun a x y => by
        change (if a = 0 then (0 : V) else x + y) =
          (if a = 0 then 0 else x) + (if a = 0 then 0 else y)
        rcases z2_cases a with rfl | rfl <;> simp [h10]
      add_smul := fun a b x => by
        change (if a + b = 0 then (0 : V) else x) =
          (if a = 0 then 0 else x) + (if b = 0 then 0 else x)
        rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
          simp [h10, h11, hv_add]
      zero_smul := fun x => ite_eq_left_iff.mpr fun h => absurd rfl h }
  have hQN : Q ≤ N := by
    rw [Subgroup.closure_le]
    rintro x ⟨g, rfl⟩
    exact hsq g
  have hQker : ∀ x (hx : x ∈ Q), ε₀ ⟨x, hQN hx⟩ = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => obtain ⟨g, rfl⟩ := hy; exact hsq1 g
    | one => exact map_one ε₀
    | mul a b ha hb iha ihb =>
      have : (⟨a * b, hQN (Q.mul_mem ha hb)⟩ : N) = ⟨a, hQN ha⟩ * ⟨b, hQN hb⟩ := rfl
      rw [this, map_mul, iha, ihb, mul_one]
    | inv a ha iha =>
      have : (⟨a⁻¹, hQN (Q.inv_mem ha)⟩ : N) = (⟨a, hQN ha⟩ : N)⁻¹ := rfl
      rw [this, map_inv, iha, inv_one]
  let W : Submodule (ZMod 2) V :=
    { carrier := {v : V | ∃ h : N, Additive.ofMul (q h.val) = v}
      zero_mem' := ⟨1, by simp⟩
      add_mem' := fun {u v} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by
        rw [← ha, ← hb]; change Additive.ofMul (q (a.val * b.val)) = _; rw [map_mul]; rfl⟩
      smul_mem' := fun c {v} ⟨a, ha⟩ => by
        rcases z2_cases c with rfl | rfl
        · exact ⟨1, by change Additive.ofMul (q 1) = (0 : ZMod 2) • v; rw [zero_smul]; simp⟩
        · exact ⟨a, by
            change Additive.ofMul (q a.val) = (1 : ZMod 2) • v; rw [one_smul]; exact ha⟩ }
  have hwd (a b : N) (hab : q a.val = q b.val) : ε₀ a = ε₀ b := by
    have hmem : a.val⁻¹ * b.val ∈ Q := QuotientGroup.eq.mp hab
    have h1 := hQker _ hmem
    have : (⟨a.val⁻¹ * b.val, hQN hmem⟩ : N) = a⁻¹ * b := rfl
    rw [this, map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  let toZ2 (u : kˣ) : ZMod 2 := if u = 1 then 0 else 1
  have toZ2_mul (u v : kˣ) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) :
      toZ2 (u * v) = toZ2 u + toZ2 v := by
    have hu' := units_sq1 u hu
    have hv' := units_sq1 v hv
    by_cases hneg : (-1 : kˣ) = 1
    · rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp [toZ2, hneg]
    · rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp [toZ2, hneg, h11]
  let f₀ : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => toZ2 (ε₀ w.property.choose)
      map_add' := fun u v => by
        have hu := u.property.choose_spec
        have hv := v.property.choose_spec
        have huv := (u + v).property.choose_spec
        have hqeq : q (u + v).property.choose.val =
            q (u.property.choose * v.property.choose).val := by
          apply Additive.ofMul.injective
          rw [huv]
          change u.val + v.val = Additive.ofMul (q (u.property.choose.val * v.property.choose.val))
          rw [map_mul]
          change u.val + v.val =
            Additive.ofMul (q u.property.choose.val) + Additive.ofMul (q v.property.choose.val)
          rw [hu, hv]
        rw [hwd _ _ hqeq, map_mul]
        exact toZ2_mul _ _ (hε₂ _) (hε₂ _)
      map_smul' := fun c u => by
        rcases z2_cases c with rfl | rfl
        · have h0 := ((0 : ZMod 2) • u).property.choose_spec
          have hq0 : q ((0 : ZMod 2) • u).property.choose.val = q (1 : N).val := by
            apply Additive.ofMul.injective
            rw [h0]
            change ((0 : ZMod 2) • u).val = Additive.ofMul (q 1)
            rw [zero_smul]; simp
          change toZ2 (ε₀ ((0 : ZMod 2) • u).property.choose) = (0 : ZMod 2) • _
          rw [hwd _ _ hq0, map_one, zero_smul]
          simp [toZ2]
        · have h1 := ((1 : ZMod 2) • u).property.choose_spec
          have hu := u.property.choose_spec
          have hq1 : q ((1 : ZMod 2) • u).property.choose.val = q u.property.choose.val := by
            apply Additive.ofMul.injective
            rw [h1, hu]
            change ((1 : ZMod 2) • u).val = u.val
            rw [one_smul]
          change toZ2 (ε₀ ((1 : ZMod 2) • u).property.choose) = (1 : ZMod 2) • _
          rw [hwd _ _ hq1, one_smul] }
  obtain ⟨f, hf⟩ := f₀.exists_extend
  let fromZ2 : ZMod 2 → kˣ := fun c => if c = 0 then 1 else -1
  have fromZ2_add (a b : ZMod 2) : fromZ2 (a + b) = fromZ2 a * fromZ2 b := by
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
      simp [fromZ2, h10, h11]
  let ε : Γ →* kˣ :=
    { toFun := fun g => fromZ2 (f (Additive.ofMul (q g)))
      map_one' := by
        change fromZ2 (f (Additive.ofMul (q 1))) = 1
        have h0 : Additive.ofMul (q 1) = (0 : V) := by simp
        rw [h0, map_zero]; simp [fromZ2]
      map_mul' := fun a b => by
        have hm : Additive.ofMul (q (a * b)) =
            (Additive.ofMul (q a) : V) + Additive.ofMul (q b) := by
          rw [map_mul]; rfl
        rw [hm, map_add, fromZ2_add] }
  refine ⟨ε, fun g => ?_, fun h => ?_⟩
  · change fromZ2 (f (Additive.ofMul (q g))) = 1 ∨ fromZ2 (f (Additive.ofMul (q g))) = -1
    rcases z2_cases (f (Additive.ofMul (q g))) with h0 | h1
    · left; rw [h0]; simp [fromZ2]
    · right; rw [h1]; simp [fromZ2, h10]
  · let w : W := ⟨Additive.ofMul (q h.val), ⟨h, rfl⟩⟩
    have hfw : f w.val = f₀ w := LinearMap.congr_fun hf w
    have hqeq : q w.property.choose.val = q h.val := Additive.ofMul.injective w.property.choose_spec
    have hval : ε h.val = fromZ2 (toZ2 (ε₀ h)) := by
      change fromZ2 (f w.val) = _
      rw [hfw]
      change fromZ2 (toZ2 (ε₀ w.property.choose)) = _
      rw [hwd _ _ hqeq]
    rw [hval]
    rcases units_sq1 (ε₀ h) (hε₂ h) with h1 | hm1
    · rw [h1]; simp [toZ2, fromZ2]
    · by_cases hneg : (-1 : kˣ) = 1
      · rw [hm1, hneg]; simp [toZ2, fromZ2]
      · rw [hm1]; simp [toZ2, fromZ2, hneg, h10]

/-- **Main Sign-Twist Rigidity Theorem for `SL₂(k)`**: over an algebraically closed field of
characteristic zero, if two `SL₂(k)` representations have equal squared traces on every group
element, then there exists a central sign character `ε : Γ →* {±1}` such that
`tr(ρ₂ g) = ε g * tr(ρ₁ g)` for all `g : Γ`, and `ρ₂` has the same semisimplification as
`ε • ρ₁`. Moreover, their commutator traces and adjoint (`PGL₂`) characters agree identically. -/
theorem exists_signTwist_of_trace_sq_eq [CharZero k] [IsAlgClosed k]
    (ρ₁ ρ₂ : Γ →* SL₂) (hsq : ∀ g, (ρ₁ g).val.trace ^ 2 = (ρ₂ g).val.trace ^ 2) :
    ∃ ε : Γ →* kˣ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
      (∀ g, (ρ₂ g).val.trace = (ε g : k) * (ρ₁ g).val.trace) ∧
      Nonempty ((Representation.ofGL
        (Matrix.SpecialLinearGroup.toGL.comp ρ₂)).semisimplification.Equiv
        (Representation.charTwist ε
          (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₁))).semisimplification) := by
  have h2 : ∀ x : k, 2 * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have finish (ε : Γ →* kˣ) (hpm : ∀ g, ε g = 1 ∨ ε g = -1)
      (htr : ∀ g, (ρ₂ g).val.trace = (ε g : k) * (ρ₁ g).val.trace) :
      ∃ ε : Γ →* kˣ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
        (∀ g, (ρ₂ g).val.trace = (ε g : k) * (ρ₁ g).val.trace) ∧
        Nonempty ((Representation.ofGL
          (Matrix.SpecialLinearGroup.toGL.comp ρ₂)).semisimplification.Equiv
          (Representation.charTwist ε
            (Representation.ofGL
              (Matrix.SpecialLinearGroup.toGL.comp ρ₁))).semisimplification) := by
    refine ⟨ε, hpm, htr, ?_⟩
    rw [Representation.nonempty_equiv_semisimplification_iff_charpoly_eq]
    intro g
    apply Representation.charpoly_eq_of_character_pow_eq rfl
    intro j _ _
    rw [Representation.char_charTwist, Representation.character_ofGL_apply,
      Representation.character_ofGL_apply]
    exact htr (g ^ j)
  by_cases hnd : ∃ a b : Γ, (ρ₁ a).val.trace ≠ 0 ∧ (ρ₁ b).val.trace ≠ 0 ∧
      (ρ₁ (a * b * a⁻¹ * b⁻¹)).val.trace ≠ 2
  · obtain ⟨a, b, ha, hb, hcomm⟩ := hnd
    by_cases hab : (ρ₁ (a * b)).val.trace ≠ 0
    · obtain ⟨ε, ⟨hpm, htr⟩, _⟩ :=
        exists_unique_signTwist_of_nonDihedral ρ₁ ρ₂ hsq ha hb hab hcomm
      exact finish ε hpm htr
    · have hab0 : (ρ₁ (a * b)).val.trace = 0 := not_not.mp hab
      have hbi : (ρ₁ b⁻¹).val.trace ≠ 0 := by
        rw [map_inv, sl2_trace_inv]; exact hb
      have habi : (ρ₁ (a * b⁻¹)).val.trace ≠ 0 := by
        have hsum := (sl2Trace ρ₁).trace_mul_add_trace_mul_inv h2 (sl2Trace_twiceDet ρ₁) a b
        simp only [sl2Trace_trace, hab0, zero_add] at hsum
        rw [hsum]; exact mul_ne_zero ha hb
      have hcomm' : (ρ₁ (a * b⁻¹ * a⁻¹ * (b⁻¹)⁻¹)).val.trace ≠ 2 := by
        have htr_eq : (ρ₁ (a * b⁻¹ * a⁻¹ * (b⁻¹)⁻¹)).val.trace =
            (ρ₁ (a * b * a⁻¹ * b⁻¹)).val.trace := by
          have h1 : a * b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ = b⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹ * (b⁻¹)⁻¹ := by group
          rw [h1]
          change (sl2Trace ρ₁).trace (b⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹ * (b⁻¹)⁻¹) = _
          rw [(sl2Trace ρ₁).conjugate,
            (sl2Trace ρ₁).trace_inv_of_twiceDet_eq_two h2 (sl2Trace_twiceDet ρ₁)]
          rfl
        rwa [htr_eq]
      obtain ⟨ε, ⟨hpm, htr⟩, _⟩ :=
        exists_unique_signTwist_of_nonDihedral ρ₁ ρ₂ hsq ha hbi habi hcomm'
      exact finish ε hpm htr
  · push Not at hnd
    have hcomm_eq := RankTwoTrace.commutator_trace_eq_of_sq_eq (sl2Trace ρ₁) (sl2Trace ρ₂) h2
      (sl2Trace_twiceDet ρ₁) (sl2Trace_twiceDet ρ₂) hsq
    have hsupp : {g : Γ | (ρ₁ g).val.trace ≠ 0} = {g : Γ | (ρ₂ g).val.trace ≠ 0} := by
      ext g
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h1 h2'
        exact h1 (sq_eq_zero_iff.mp ((hsq g).trans (by rw [h2']; norm_num)))
      · intro h2' h1
        exact h2' (sq_eq_zero_iff.mp ((hsq g).symm.trans (by rw [h1]; norm_num)))
    have hnd2 : ∀ a b : Γ, (ρ₂ a).val.trace ≠ 0 → (ρ₂ b).val.trace ≠ 0 →
        (ρ₂ (a * b * a⁻¹ * b⁻¹)).val.trace = 2 := by
      intro a b ha hb
      have ha1 : (ρ₁ a).val.trace ≠ 0 := by
        intro h0; exact ha (sq_eq_zero_iff.mp ((hsq a).symm.trans (by rw [h0]; norm_num)))
      have hb1 : (ρ₁ b).val.trace ≠ 0 := by
        intro h0; exact hb (sq_eq_zero_iff.mp ((hsq b).symm.trans (by rw [h0]; norm_num)))
      change (sl2Trace ρ₂).trace (a * b * a⁻¹ * b⁻¹) = 2
      rw [← hcomm_eq a b]
      exact hnd a b ha1 hb1
    obtain ⟨χ₁, hχ₁⟩ := exists_diag_trace_of_commutator_trace_two_on_support ρ₁ hnd
    obtain ⟨χ₂', hχ₂'⟩ := exists_diag_trace_of_commutator_trace_two_on_support ρ₂ hnd2
    let N := Subgroup.closure {g : Γ | (ρ₁ g).val.trace ≠ 0}
    let eN : N ≃* Subgroup.closure {g : Γ | (ρ₂ g).val.trace ≠ 0} :=
      MulEquiv.subgroupCongr (congrArg Subgroup.closure hsupp)
    let χ₂ : N →* kˣ := χ₂'.comp eN.toMonoidHom
    have hχ₂ (h : N) : (ρ₂ h.val).val.trace = (χ₂ h : k) + ((χ₂ h)⁻¹ : k) := hχ₂' (eN h)
    obtain ⟨ε₀, hε₀₂, hε₀tr⟩ := exists_signTwist_of_diag_traces χ₁ χ₂ (fun h => by
      rw [← hχ₁ h, ← hχ₂ h, hsq h.val])
    have hsq_mem (g : Γ) : g * g ∈ N := by
      by_cases hg : (ρ₁ g).val.trace ≠ 0
      · exact N.mul_mem (Subgroup.subset_closure hg) (Subgroup.subset_closure hg)
      · have hg0 : (ρ₁ g).val.trace = 0 := not_not.mp hg
        have hgg : (ρ₁ (g * g)).val.trace = -2 := by
          have hd := sl2Trace_twiceDet ρ₁ g
          simp only [RankTwoTrace.twiceDet, sl2Trace_trace, hg0] at hd
          linear_combination -hd
        exact Subgroup.subset_closure (show (ρ₁ (g * g)).val.trace ≠ 0 by rw [hgg]; norm_num)
    have hsq_one (g : Γ) : ε₀ ⟨g * g, hsq_mem g⟩ = 1 := by
      by_cases hg : g ∈ N
      · have : (⟨g * g, hsq_mem g⟩ : N) = ⟨g, hg⟩ * ⟨g, hg⟩ := rfl
        rw [this, map_mul, ← sq, hε₀₂]
      · have hg0 : (ρ₁ g).val.trace = 0 := by
          by_contra hne; exact hg (Subgroup.subset_closure hne)
        have hg0' : (ρ₂ g).val.trace = 0 :=
          sq_eq_zero_iff.mp ((hsq g).symm.trans (by rw [hg0]; norm_num))
        have hgg1 : (ρ₁ (g * g)).val.trace = -2 := by
          have hd := sl2Trace_twiceDet ρ₁ g
          simp only [RankTwoTrace.twiceDet, sl2Trace_trace, hg0] at hd
          linear_combination -hd
        have hgg2 : (ρ₂ (g * g)).val.trace = -2 := by
          have hd := sl2Trace_twiceDet ρ₂ g
          simp only [RankTwoTrace.twiceDet, sl2Trace_trace, hg0'] at hd
          linear_combination -hd
        have heq := hε₀tr ⟨g * g, hsq_mem g⟩
        rw [← hχ₁, ← hχ₂, hgg1, hgg2] at heq
        exact Units.ext (by rw [Units.val_one]; linear_combination heq / 2)
    obtain ⟨ε, hpm, hext⟩ := extend_signHom_from_squares_le ε₀ hε₀₂ hsq_mem hsq_one
    refine finish ε hpm (fun g => ?_)
    by_cases hg : (ρ₁ g).val.trace ≠ 0
    · let hN : N := ⟨g, Subgroup.subset_closure hg⟩
      have h1 := hε₀tr hN
      rw [← hχ₁ hN, ← hχ₂ hN, ← hext hN] at h1
      exact h1
    · have hg0 : (ρ₁ g).val.trace = 0 := not_not.mp hg
      have hg0' : (ρ₂ g).val.trace = 0 :=
        sq_eq_zero_iff.mp ((hsq g).symm.trans (by rw [hg0]; norm_num))
      rw [hg0, hg0', mul_zero]

/-- Uniqueness of the central sign twist whenever nonzero traces generate `Γ`. -/
theorem signTwist_unique_of_closure_support_eq_top
    (ρ₁ ρ₂ : Γ →* SL₂)
    (hgen : Subgroup.closure {g : Γ | (ρ₁ g).val.trace ≠ 0} = ⊤)
    {ε₁ ε₂ : Γ →* kˣ}
    (h₁ : ∀ g, (ρ₂ g).val.trace = (ε₁ g : k) * (ρ₁ g).val.trace)
    (h₂ : ∀ g, (ρ₂ g).val.trace = (ε₂ g : k) * (ρ₁ g).val.trace) :
    ε₁ = ε₂ := by
  have hle : Subgroup.closure {g : Γ | (ρ₁ g).val.trace ≠ 0} ≤ MonoidHom.eqLocus ε₁ ε₂ := by
    rw [Subgroup.closure_le]
    intro g hg
    change ε₁ g = ε₂ g
    have h0 : ((ε₁ g : k) - (ε₂ g : k)) * (ρ₁ g).val.trace = 0 := by
      linear_combination -(h₁ g) + (h₂ g)
    exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hg))
  rw [hgen, top_le_iff] at hle
  ext g
  have : g ∈ MonoidHom.eqLocus ε₁ ε₂ := by rw [hle]; trivial
  exact congrArg Units.val this

/-- For non-dihedral `SL₂(k)` representations (those admitting a pair of nonzero-trace elements
with commutator trace `≠ 2`), the central sign twist realizing equal squared traces is unique. -/
theorem exists_unique_signTwist_of_trace_sq_eq [CharZero k]
    (ρ₁ ρ₂ : Γ →* SL₂) (hsq : ∀ g, (ρ₁ g).val.trace ^ 2 = (ρ₂ g).val.trace ^ 2)
    (hnd : ∃ a b : Γ, (ρ₁ a).val.trace ≠ 0 ∧ (ρ₁ b).val.trace ≠ 0 ∧
      (ρ₁ (a * b * a⁻¹ * b⁻¹)).val.trace ≠ 2) :
    ∃! ε : Γ →* kˣ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
      ∀ g, (ρ₂ g).val.trace = (ε g : k) * (ρ₁ g).val.trace := by
  have h2 : ∀ x : k, 2 * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.mp hx).resolve_left (by norm_num)
  obtain ⟨a, b, ha, hb, hcomm⟩ := hnd
  by_cases hab : (ρ₁ (a * b)).val.trace ≠ 0
  · exact exists_unique_signTwist_of_nonDihedral ρ₁ ρ₂ hsq ha hb hab hcomm
  · have hab0 : (ρ₁ (a * b)).val.trace = 0 := not_not.mp hab
    have hbi : (ρ₁ b⁻¹).val.trace ≠ 0 := by
      rw [map_inv, sl2_trace_inv]; exact hb
    have habi : (ρ₁ (a * b⁻¹)).val.trace ≠ 0 := by
      have hsum := (sl2Trace ρ₁).trace_mul_add_trace_mul_inv h2 (sl2Trace_twiceDet ρ₁) a b
      simp only [sl2Trace_trace, hab0, zero_add] at hsum
      rw [hsum]; exact mul_ne_zero ha hb
    have hcomm' : (ρ₁ (a * b⁻¹ * a⁻¹ * (b⁻¹)⁻¹)).val.trace ≠ 2 := by
      have htr_eq : (ρ₁ (a * b⁻¹ * a⁻¹ * (b⁻¹)⁻¹)).val.trace =
          (ρ₁ (a * b * a⁻¹ * b⁻¹)).val.trace := by
        have h1 : a * b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ = b⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹ * (b⁻¹)⁻¹ := by group
        rw [h1]
        change (sl2Trace ρ₁).trace (b⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹ * (b⁻¹)⁻¹) = _
        rw [(sl2Trace ρ₁).conjugate,
          (sl2Trace ρ₁).trace_inv_of_twiceDet_eq_two h2 (sl2Trace_twiceDet ρ₁)]
        rfl
      rwa [htr_eq]
    exact exists_unique_signTwist_of_nonDihedral ρ₁ ρ₂ hsq ha hbi habi hcomm'

/-- If two `SL₂(k)` representations have equal polarized pair products `tr(g) tr(h)` for all
`g, h : Γ`, then in characteristic zero their traces agree identically and their
semisimplifications are equivalent (the trivial sign twist `ε = 1`). -/
theorem nonempty_equiv_semisimplification_of_pairProduct_eq [CharZero k]
    (ρ₁ ρ₂ : Γ →* SL₂)
    (hpair : ∀ g h : Γ, (ρ₁ g).val.trace * (ρ₁ h).val.trace =
      (ρ₂ g).val.trace * (ρ₂ h).val.trace) :
    (∀ g, (ρ₂ g).val.trace = (ρ₁ g).val.trace) ∧
      Nonempty ((Representation.ofGL
        (Matrix.SpecialLinearGroup.toGL.comp ρ₂)).semisimplification.Equiv
        (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₁)).semisimplification) := by
  have htr : ∀ g, (ρ₂ g).val.trace = (ρ₁ g).val.trace := fun g => by
    have h := hpair g 1
    simp only [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat] at h
    linear_combination -h / 2
  refine ⟨htr, ?_⟩
  rw [Representation.nonempty_equiv_semisimplification_iff_charpoly_eq]
  intro g
  apply Representation.charpoly_eq_of_character_pow_eq rfl
  intro j _ _
  rw [Representation.character_ofGL_apply, Representation.character_ofGL_apply]
  exact htr (g ^ j)

end SL2Helpers

end SignTwistRigidity

/-! ### Part 4: Descent to deck-displacement zero and localization compatibility -/

section DeckZeroDescent

variable {Γ M R A : Type*} [Group Γ] [CommGroup M] [CommRing R] [CommRing A] [Algebra R A]

/-- Twist a rank-two trace by a central deck-scaling character `c : M →* Aˣ` pulled back along
the deck-displacement homomorphism `δ : Γ →* M`. -/
def RankTwoTrace.deckTwist (T : RankTwoTrace Γ A) (δ : Γ →* M) (c : M →* Aˣ) :
    RankTwoTrace Γ A :=
  T.twist ((Units.coeHom A).comp (c.comp δ))

@[simp]
theorem RankTwoTrace.deckTwist_trace (T : RankTwoTrace Γ A) (δ : Γ →* M) (c : M →* Aˣ) (g : Γ) :
    (T.deckTwist δ c).trace g = (c (δ g) : A) * T.trace g := rfl

/-- The set of degree-zero trace words `T(g₁) ⋯ T(gᵣ)` with total deck displacement
`δ(g₁) ⋯ δ(gᵣ) = 1` (F l.3100–3109). -/
def deckZeroGenerators (T : RankTwoTrace Γ A) (δ : Γ →* M) : Set A :=
  {a : A | ∃ l : List Γ, (l.map δ).prod = 1 ∧ a = (l.map T.trace).prod}

/-- The deck-displacement-zero subalgebra generated by degree-zero trace words (F l.3100–3109). -/
def deckZeroSubalgebra (T : RankTwoTrace Γ A) (δ : Γ →* M) : Subalgebra R A :=
  Algebra.adjoin R (deckZeroGenerators T δ)

/-- Every trace of an element in `ker δ` lies in `deckZeroSubalgebra`. -/
theorem trace_mem_deckZeroSubalgebra_of_ker (T : RankTwoTrace Γ A) (δ : Γ →* M)
    {g : Γ} (hg : δ g = 1) :
    T.trace g ∈ deckZeroSubalgebra (R := R) T δ :=
  Algebra.subset_adjoin ⟨[g], by simp [hg], by simp⟩

/-- Every commutator trace lies in `deckZeroSubalgebra`, since `M` is commutative. -/
theorem commutator_trace_mem_deckZeroSubalgebra (T : RankTwoTrace Γ A) (δ : Γ →* M) (g h : Γ) :
    T.trace (g * h * g⁻¹ * h⁻¹) ∈ deckZeroSubalgebra (R := R) T δ := by
  apply trace_mem_deckZeroSubalgebra_of_ker
  simp

/-- Every paired trace `P_g = T(g) T(g⁻¹)` has deck displacement `δ(g) δ(g⁻¹) = 1`, hence lies in
`deckZeroSubalgebra`. -/
theorem pairedTrace_mem_deckZeroSubalgebra (T : RankTwoTrace Γ A) (δ : Γ →* M) (g : Γ) :
    T.pairedTrace g ∈ deckZeroSubalgebra (R := R) T δ :=
  Algebra.subset_adjoin ⟨[g, g⁻¹], by simp, by simp [RankTwoTrace.pairedTrace]⟩

theorem pairedAlgebra_le_deckZeroSubalgebra (T : RankTwoTrace Γ A) (δ : Γ →* M) :
    pairedAlgebra (R := R) T ≤ deckZeroSubalgebra (R := R) T δ := by
  apply Algebra.adjoin_le
  rintro _ ⟨g, rfl⟩
  exact pairedTrace_mem_deckZeroSubalgebra T δ g

theorem squareAlgebra_le_deckZeroSubalgebra (T : RankTwoTrace Γ A) (δ : Γ →* M)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2) :
    squareAlgebra (R := R) T.trace ≤ deckZeroSubalgebra (R := R) T δ := by
  rw [← pairedAlgebra_eq_squareAlgebra (R := R) T h2 hdet]
  exact pairedAlgebra_le_deckZeroSubalgebra T δ

theorem deckZeroSubalgebra_le_fullTraceAlgebra (T : RankTwoTrace Γ A) (δ : Γ →* M) :
    deckZeroSubalgebra (R := R) T δ ≤ fullTraceAlgebra (R := R) T := by
  apply Algebra.adjoin_le
  rintro _ ⟨l, _, rfl⟩
  have hmem : ∀ l : List Γ, (l.map T.trace).prod ∈ fullTraceAlgebra (R := R) T := by
    intro ls
    induction ls with
    | nil => exact (fullTraceAlgebra (R := R) T).one_mem
    | cons g gs ih =>
      simpa only [List.map_cons, List.prod_cons] using
        (fullTraceAlgebra (R := R) T).mul_mem (Algebra.subset_adjoin ⟨g, rfl⟩) ih
  exact hmem l

private theorem list_prod_deckTwist (T : RankTwoTrace Γ A) (δ : Γ →* M) (c : M →* Aˣ)
    (l : List Γ) :
    (l.map (T.deckTwist δ c).trace).prod = (c (l.map δ).prod : A) * (l.map T.trace).prod := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, RankTwoTrace.deckTwist_trace, map_mul,
      Units.val_mul, ih]
    ring

/-- The deck-displacement-zero subalgebra is invariant under every central deck twist
`c : M →* Aˣ`. -/
theorem deckZeroSubalgebra_deckTwist (T : RankTwoTrace Γ A) (δ : Γ →* M) (c : M →* Aˣ) :
    deckZeroSubalgebra (R := R) (T.deckTwist δ c) δ = deckZeroSubalgebra (R := R) T δ := by
  have hgen : deckZeroGenerators (T.deckTwist δ c) δ = deckZeroGenerators T δ := by
    ext a
    constructor <;> rintro ⟨l, hl, rfl⟩ <;> refine ⟨l, hl, ?_⟩
    · rw [list_prod_deckTwist, hl, map_one, Units.val_one, one_mul]
    · rw [list_prod_deckTwist, hl, map_one, Units.val_one, one_mul]
  simp only [deckZeroSubalgebra, hgen]

/-- Any `R`-algebra endomorphism `σ : A →ₐ[R] A` implementing deck scaling
`σ (T.trace g) = c (δ g) * T.trace g` fixes every element of `deckZeroSubalgebra` pointwise. -/
theorem deckScaling_fixes_deckZeroSubalgebra (T : RankTwoTrace Γ A) (δ : Γ →* M)
    (c : M →* Aˣ) (σ : A →ₐ[R] A)
    (hσ : ∀ g : Γ, σ (T.trace g) = (c (δ g) : A) * T.trace g)
    {x : A} (hx : x ∈ deckZeroSubalgebra (R := R) T δ) :
    σ x = x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    have hprod :
        ∀ ls : List Γ, σ (ls.map T.trace).prod = (ls.map (T.deckTwist δ c).trace).prod := by
      intro ls
      induction ls with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, hσ g, ih]
        rfl
    rw [hprod l, list_prod_deckTwist, hl, map_one, Units.val_one, one_mul]
  | algebraMap r => exact σ.commutes r
  | add a b _ _ iha ihb => rw [map_add, iha, ihb]
  | mul a b _ _ iha ihb => rw [map_mul, iha, ihb]

/-- **Descent to deck-displacement zero (`F l.3100–3109`)**: every field point `χ` of
`deckZeroSubalgebra` over an algebraically closed characteristic-zero field lifts to a point `ψ`
of `fullTraceAlgebra` preserving all pin denominators and yields a semisimple `SL₂(k)`
representation whose `PGL₂` (adjoint) character, `ker δ` character, and commutator traces depend
only on `χ`. -/
theorem exists_specialLinearRep_of_deckZeroPoint {k : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] (T : RankTwoTrace Γ A) (δ : Γ →* M)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2)
    (χ : deckZeroSubalgebra (R := R) T δ →+* k) :
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* k)
      (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k),
      ψ.comp (Subalgebra.inclusion (deckZeroSubalgebra_le_fullTraceAlgebra T δ)).toRingHom = χ ∧
      (pinDenominators ψ).comap
        (Subalgebra.inclusion (deckZeroSubalgebra_le_fullTraceAlgebra T δ)).toRingHom =
        pinDenominators χ ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = ψ ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (∀ g, (adRep ρ).character g =
        χ ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩) ∧
      (∀ g : δ.ker, (ρ g.val).val.trace =
        χ ⟨T.trace g.val, trace_mem_deckZeroSubalgebra_of_ker T δ g.property⟩) ∧
      (∀ g h : Γ, (ρ (g * h * g⁻¹ * h⁻¹)).val.trace =
        χ ⟨T.trace (g * h * g⁻¹ * h⁻¹), commutator_trace_mem_deckZeroSubalgebra T δ g h⟩) := by
  have hsq := squareAlgebra_le_deckZeroSubalgebra (R := R) T δ h2 hdet
  have hle := deckZeroSubalgebra_le_fullTraceAlgebra (R := R) T δ
  obtain ⟨ψ, ρ, hcomp, hpin, hss, hρ, hρ2⟩ :=
    exists_specialLinearRep_of_subalgebraPoint T hsq hle hdet χ
  refine ⟨ψ, ρ, hcomp, hpin, hss, hρ, fun g => ?_, fun g => ?_, fun g h => ?_⟩
  · rw [adRep_character, hρ2 g]
    congr 1
    exact Subtype.ext (T.pairedTrace_eq_sq h2 hdet g).symm
  · rw [hρ g.val]
    exact DFunLike.congr_fun hcomp
      ⟨T.trace g.val, trace_mem_deckZeroSubalgebra_of_ker T δ g.property⟩
  · rw [hρ (g * h * g⁻¹ * h⁻¹)]
    exact DFunLike.congr_fun hcomp
      ⟨T.trace (g * h * g⁻¹ * h⁻¹), commutator_trace_mem_deckZeroSubalgebra T δ g h⟩

/-- Independence of the lift: any two semisimple `SL₂(k)` realizations of the same
deck-displacement-zero point `χ` have identical `PGL₂` characters, differ globally by a central
sign twist `ε : Γ →* {±1}`, and have equivalent semisimplifications on `ker δ`. -/
theorem deckZeroPoint_rep_comparison {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (T : RankTwoTrace Γ A) (δ : Γ →* M)
    (χ : deckZeroSubalgebra (R := R) T δ →+* k)
    {ρ₁ ρ₂ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k}
    (hss₁ :
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₁)).IsSemisimpleRepresentation)
    (hss₂ :
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₂)).IsSemisimpleRepresentation)
    (had₁ : ∀ g, (adRep ρ₁).character g =
      χ ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩)
    (had₂ : ∀ g, (adRep ρ₂).character g =
      χ ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩)
    (hker₁ : ∀ g : δ.ker, (ρ₁ g.val).val.trace =
      χ ⟨T.trace g.val, trace_mem_deckZeroSubalgebra_of_ker T δ g.property⟩)
    (hker₂ : ∀ g : δ.ker, (ρ₂ g.val).val.trace =
      χ ⟨T.trace g.val, trace_mem_deckZeroSubalgebra_of_ker T δ g.property⟩) :
    (∀ g, (adRep ρ₁).character g = (adRep ρ₂).character g) ∧
    (∃ ε : Γ →* kˣ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
      Nonempty ((Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₂)).Equiv
        (Representation.charTwist ε
          (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₁))))) ∧
    Nonempty ((Representation.semisimplification
      ((Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₂)).comp δ.ker.subtype)).Equiv
      (Representation.semisimplification
        ((Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₁)).comp δ.ker.subtype))) := by
  have hsq : ∀ g, (ρ₁ g).val.trace ^ 2 = (ρ₂ g).val.trace ^ 2 := fun g => by
    rw [← adRep_character, ← adRep_character, had₁ g, had₂ g]
  obtain ⟨ε, hpm, _, ⟨heq_ss⟩⟩ := exists_signTwist_of_trace_sq_eq ρ₁ ρ₂ hsq
  let _ := hss₁
  let _ := hss₂
  let _ : (Representation.charTwist ε
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ₁))).IsSemisimpleRepresentation :=
    (isSemisimpleRepresentation_charTwist_iff ε _).mpr hss₁
  obtain ⟨e₂⟩ := (Representation.ofGL
    (Matrix.SpecialLinearGroup.toGL.comp ρ₂)).nonempty_equiv_semisimplification_iff.mpr hss₂
  obtain ⟨e₁⟩ := (Representation.charTwist ε
    (Representation.ofGL
      (Matrix.SpecialLinearGroup.toGL.comp ρ₁))).nonempty_equiv_semisimplification_iff.mpr ‹_›
  refine ⟨fun g => (had₁ g).trans (had₂ g).symm, ⟨ε, hpm, ⟨(e₂.symm.trans heq_ss).trans e₁⟩⟩, ?_⟩
  rw [Representation.nonempty_equiv_semisimplification_iff_charpoly_eq]
  intro g
  apply Representation.charpoly_eq_of_character_pow_eq rfl
  intro j _ _
  simp only [Representation.character_comp, Function.comp_apply,
    Representation.character_ofGL_apply]
  exact (hker₂ (g ^ j)).trans (hker₁ (g ^ j)).symm

/-- Localization commutes with integral point lifting: inverting any submonoid `S` of
`pinDenominators χ` yields a commutative square of ring homomorphisms over the localized
rings. -/
theorem exists_localized_lift_of_isIntegral {B C K : Type*} [CommRing B] [CommRing C]
    [Algebra B C] [Algebra.IsIntegral B C] [FaithfulSMul B C]
    [Field K] [IsAlgClosed K] (χ : B →+* K)
    (S : Submonoid B) (hS : S ≤ pinDenominators χ) :
    let iS : Localization S →+* Localization (S.map (algebraMap B C)) :=
      IsLocalization.map (Localization (S.map (algebraMap B C)))
        (algebraMap B C) (Submonoid.le_comap_map S)
    let χS : Localization S →+* K :=
      IsLocalization.lift (M := S) (g := χ) fun s => isUnit_iff_ne_zero.mpr (hS s.property)
    ∃ (ψ : C →+* K) (ψS : Localization (S.map (algebraMap B C)) →+* K),
      ψ.comp (algebraMap B C) = χ ∧
      ψS.comp (algebraMap C (Localization (S.map (algebraMap B C)))) = ψ ∧
      ψS.comp iS = χS ∧
      (pinDenominators ψ).comap (algebraMap B C) = pinDenominators χ := by
  intro iS χS
  obtain ⟨ψ, hcomp, hpin⟩ := exists_ringHom_over_of_isIntegral (B := B) (C := C) χ
  have hS' : ∀ y : S.map (algebraMap B C), IsUnit (ψ y.val) := by
    rintro ⟨_, s, hs, rfl⟩
    rw [isUnit_iff_ne_zero]
    change (ψ.comp (algebraMap B C)) s ≠ 0
    rw [hcomp]
    exact hS hs
  let ψS : Localization (S.map (algebraMap B C)) →+* K :=
    IsLocalization.lift (M := S.map (algebraMap B C)) (g := ψ) hS'
  have hψS : ψS.comp (algebraMap C (Localization (S.map (algebraMap B C)))) = ψ := by
    ext c
    exact IsLocalization.lift_eq hS' c
  have hsq_comm : ψS.comp iS = χS := by
    apply IsLocalization.ringHom_ext S
    ext b
    simp only [RingHom.comp_apply, iS, χS, ψS, IsLocalization.map_eq, IsLocalization.lift_eq]
    exact DFunLike.congr_fun hcomp b
  exact ⟨ψ, ψS, hcomp, hψS, hsq_comm, hpin⟩

/-- **Localization compatibility for deck-displacement-zero descent**: inverting any denominator
`s ∈ deckZeroSubalgebra` with `χ s ≠ 0` commutes with the integral lift to `fullTraceAlgebra`
and preserves the semisimple `SL₂(k)` realization and all pin denominators. -/
theorem exists_specialLinearRep_of_deckZero_localized {k : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] (T : RankTwoTrace Γ A) (δ : Γ →* M)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2)
    (χ : deckZeroSubalgebra (R := R) T δ →+* k)
    (s : deckZeroSubalgebra (R := R) T δ) (hs : χ s ≠ 0) :
    let incl :=
      (Subalgebra.inclusion (deckZeroSubalgebra_le_fullTraceAlgebra (R := R) T δ)).toRingHom
    let S := Submonoid.powers s
    let iS : Localization S →+* Localization (S.map incl) :=
      IsLocalization.map (Localization (S.map incl)) incl (Submonoid.le_comap_map S)
    let χS : Localization S →+* k :=
      IsLocalization.lift (M := S) (g := χ) (by
        rintro ⟨_, n, rfl⟩
        rw [isUnit_iff_ne_zero, map_pow]
        exact pow_ne_zero n hs)
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* k)
      (ψS : Localization (S.map incl) →+* k)
      (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k),
      ψ.comp incl = χ ∧
      ψS.comp (algebraMap (fullTraceAlgebra (R := R) T) _) = ψ ∧
      ψS.comp iS = χS ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      IsUnit (ψ (incl s)) ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace =
        ψS (algebraMap (fullTraceAlgebra (R := R) T) _
          ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩)) ∧
      (∀ g, (adRep ρ).character g =
        χS (algebraMap (deckZeroSubalgebra (R := R) T δ) _
          ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩)) := by
  intro incl S iS χS
  have hsq := squareAlgebra_le_deckZeroSubalgebra (R := R) T δ h2 hdet
  have hle := deckZeroSubalgebra_le_fullTraceAlgebra (R := R) T δ
  let _ : Algebra (deckZeroSubalgebra (R := R) T δ) (fullTraceAlgebra (R := R) T) :=
    incl.toAlgebra
  have _ : Algebra.IsIntegral (deckZeroSubalgebra (R := R) T δ) (fullTraceAlgebra (R := R) T) :=
    isIntegral_fullTraceAlgebra_of_square_le T hsq hle
  have _ : FaithfulSMul (deckZeroSubalgebra (R := R) T δ) (fullTraceAlgebra (R := R) T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective hle)
  have hS : S ≤ pinDenominators χ := by
    rintro _ ⟨n, rfl⟩
    change χ (s ^ n) ≠ 0
    rw [map_pow]
    exact pow_ne_zero n hs
  obtain ⟨ψ, ψS, hcomp, hψS, hcomm, hpin⟩ :=
    exists_localized_lift_of_isIntegral (B := deckZeroSubalgebra (R := R) T δ)
      (C := fullTraceAlgebra (R := R) T) χ S hS
  obtain ⟨ρ, hss, hρ⟩ := T.exists_specialLinearRep_of_point
    (fullTraceAlgebra (R := R) T).toSubring (fun g => Algebra.subset_adjoin ⟨g, rfl⟩) ψ hdet
  refine ⟨ψ, ψS, ρ, hcomp, hψS, hcomm, hpin, ?_, hss, fun g => ?_, fun g => ?_⟩
  · rw [isUnit_iff_ne_zero]
    have h1 := DFunLike.congr_fun hcomp s
    change ψ (incl s) = χ s at h1
    rw [h1]
    exact hs
  · rw [hρ g]
    exact (DFunLike.congr_fun hψS ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩).symm
  · rw [adRep_character, hρ g, ← map_pow]
    have hval : (⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : fullTraceAlgebra (R := R) T) ^ 2 =
        incl ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩ :=
      Subtype.ext (T.pairedTrace_eq_sq h2 hdet g).symm
    rw [hval]
    have h1 := DFunLike.congr_fun hcomp ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩
    have h2' : χS (algebraMap (deckZeroSubalgebra (R := R) T δ) _
        ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩) =
        χ ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩ :=
      IsLocalization.lift_eq _ _
    exact h1.trans h2'.symm

end DeckZeroDescent

end ExoticS4.SweepAlgebra
