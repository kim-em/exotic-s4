import ExoticS4.Paper.Detection
import ExoticS4.Paper.Characters.ConcretePinExternalRigidity
import ExoticS4.Paper.Characters.TwoPrimeRigidMatchedPin
import ExoticS4.Paper.Characters.UnconditionalCycleFace

/-!
# Functorial pin transport, scalar extension, and `DetectionPin` assembly (C7)

This file bridges the concrete rigid matched pins of `TwoPrimeRigidMatchedPin` and the
external-rigidity and finite-word pole-exclusion theorems of `ConcretePinExternalRigidity` across
`BarGroups.MarkedEquiv` and `SphereGroupMarking` directly into `MatchedPin`, `DetectionPin`,
`BasedPageLoops`, and `ExternalPinWord` (paper X, Sections 2–3 and lines 1998–2024, 2130–2219):

1. **Functorial transport along `BarGroups.MarkedEquiv`:** `refl`, `symm`, `trans`,
   `mapExternalWord`, `mapExternalPinWord`, `MatchedPinData.transport`, and exact preservation of
   `PolygonMatched`, `Rigid`, `AffineRigid`, `Realizable`, whole-bar Zariski density, tangent
   differentials, and finite-word pole exclusion.
2. **Base change / scalar extension of `MatchedPinData`:** `MatchedPinData.baseChange` along any
   field homomorphism `f : K →+* L` (and `MatchedPinData.extendScalars` for `[Algebra K L]`),
   preserving `PolygonMatched`, `MatchingEquations`, Jacobian rank 3, `dense_constituent` (via
   `sl2_zariski_dense_extendScalars`), `Rigid`, `AffineRigid`, and `Realizable`.
3. **Transport and base change of `NarrowMarking`, `MatchedPin`, and `BasedPageLoops`, and direct
   assembly of `DetectionPin` on `DetectionManifold`:** `MarkedBarSpace.transport`,
   `NarrowMarking.transport`, `NarrowMarking.baseChange`, `MatchedPin.transport`,
   `MatchedPin.baseChange`, `BasedPageLoops.transport`, `BasedPageLoops.baseChange`, and direct
   constructors `DetectionPin.ofSatellitePinData`, `DetectionPin.ofSatellitePinDataPlaced` (with
   `pin_bar` satisfied definitionally), `DetectionPin.ofSatellitePinDataBaseChange`, and
   `DetectionPin.ofSatelliteMatchedPin`.
4. **Page-loop conjugacy invariance and finite-word pole exclusion:** `BasedPageLoops.Words` maps
   into conjugacy classes of `ExternalPinWord` and `ExternalWord`, `BasedPageLoops.atPin` is
   invariant under `IsConj`, every `DetectionPin m` is `Realizable`, and every finite collection
   of `BasedPageLoops.Words` satisfies finite-word pole exclusion over any Noetherian ring `R`.
5. **Arbitrarily large two-prime rigid pins for `BarGroups.MarkedEquiv`-marked spheres:**
   `exists_two_prime_rigid_matchedPin_transport` and
   `exists_two_prime_rigid_matchedPin_for_sphere_marking` wire
   `TwoPrimeRigidMatchedPin.exists_two_prime_rigid_matchedPin` directly with transport and base
   change.
-/

namespace ExoticS4

open Matrix

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 1. Functoriality of `BarGroups.MarkedEquiv`, `ExternalWord`, and `ExternalPinWord` -/

section MarkedEquivFunctoriality

/-- The identity marked equivalence on `BarGroups`. -/
def BarGroups.MarkedEquiv.refl (A : BarGroups) : BarGroups.MarkedEquiv A A where
  group _ := MulEquiv.refl _
  piece _ _ := MulEquiv.refl _
  incl_eq _ _ _ := rfl
  selfA_eq _ := rfl
  selfB_eq _ := rfl
  external_eq _ := rfl
  longitude_eq _ := rfl
  meridian_eq _ := rfl

/-- The inverse of a marked equivalence between `BarGroups`. -/
def BarGroups.MarkedEquiv.symm {A B : BarGroups} (e : BarGroups.MarkedEquiv A B) :
    BarGroups.MarkedEquiv B A where
  group i := (e.group i).symm
  piece i j := (e.piece i j).symm
  incl_eq i j g := by
    apply (e.group i).injective
    rw [MulEquiv.apply_symm_apply, e.incl_eq, MulEquiv.apply_symm_apply]
  selfA_eq i := (MulEquiv.symm_apply_eq (e.group i)).mpr (e.selfA_eq i).symm
  selfB_eq i := (MulEquiv.symm_apply_eq (e.group i)).mpr (e.selfB_eq i).symm
  external_eq i := (MulEquiv.symm_apply_eq (e.group i)).mpr (e.external_eq i).symm
  longitude_eq i := (MulEquiv.symm_apply_eq (e.group i)).mpr (e.longitude_eq i).symm
  meridian_eq i := (MulEquiv.symm_apply_eq (e.group i.castSucc)).mpr (e.meridian_eq i).symm

/-- Composition of marked equivalences between `BarGroups`. -/
def BarGroups.MarkedEquiv.trans {A B C : BarGroups}
    (e₁ : BarGroups.MarkedEquiv A B) (e₂ : BarGroups.MarkedEquiv B C) :
    BarGroups.MarkedEquiv A C where
  group i := (e₁.group i).trans (e₂.group i)
  piece i j := (e₁.piece i j).trans (e₂.piece i j)
  incl_eq i j g := by
    change e₂.group i (e₁.group i (A.incl i j g)) = C.incl i j (e₂.piece i j (e₁.piece i j g))
    rw [e₁.incl_eq, e₂.incl_eq]
  selfA_eq i := by
    change e₂.group i (e₁.group i (A.selfA i)) = C.selfA i
    rw [e₁.selfA_eq, e₂.selfA_eq]
  selfB_eq i := by
    change e₂.group i (e₁.group i (A.selfB i)) = C.selfB i
    rw [e₁.selfB_eq, e₂.selfB_eq]
  external_eq i := by
    change e₂.group i (e₁.group i (A.ext i)) = C.ext i
    rw [e₁.external_eq, e₂.external_eq]
  longitude_eq i := by
    change e₂.group i (e₁.group i (A.long i)) = C.long i
    rw [e₁.longitude_eq, e₂.longitude_eq]
  meridian_eq i := by
    change e₂.group i.castSucc (e₁.group i.castSucc (A.gluingMeridian i)) = C.gluingMeridian i
    rw [e₁.meridian_eq, e₂.meridian_eq]

/-- A marked equivalence induces a bijection on external words of each bar. -/
def BarGroups.MarkedEquiv.mapExternalWord {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (i : Fin 3) :
    ExternalWord A i ≃ ExternalWord B i where
  toFun
    | .piece j g => .piece j (e.piece i j g)
    | .circle => .circle
  invFun
    | .piece j g => .piece j ((e.piece i j).symm g)
    | .circle => .circle
  left_inv
    | .piece j g => by simp
    | .circle => rfl
  right_inv
    | .piece j g => by simp
    | .circle => rfl

/-- `mapExternalWord` intertwines `ExternalWord.eval` with `e.group`. -/
theorem BarGroups.MarkedEquiv.eval_mapExternalWord {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (i : Fin 3) (w : ExternalWord A i) :
    (e.mapExternalWord i w).eval = e.group i w.eval := by
  cases w with
  | piece j g => exact (e.incl_eq i j g).symm
  | circle => exact (e.external_eq i).symm

/-- The inverse `mapExternalWord.symm` intertwines `ExternalWord.eval` with `(e.group i).symm`. -/
theorem BarGroups.MarkedEquiv.eval_mapExternalWord_symm {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (i : Fin 3) (w : ExternalWord B i) :
    ((e.mapExternalWord i).symm w).eval = (e.group i).symm w.eval := by
  cases w with
  | piece j g => exact (e.symm.incl_eq i j g).symm
  | circle => exact (e.symm.external_eq i).symm

/-- A marked equivalence preserves the external-pin-word predicate in each bar group. -/
theorem BarGroups.MarkedEquiv.externalPinWord_pred_iff {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (i : Fin 3) (g : A.H i) :
    ((∃ j, e.group i g ∈ (B.incl i j).range) ∨
        e.group i g = B.ext i ∨ e.group i g = (B.ext i)⁻¹) ↔
      ((∃ j, g ∈ (A.incl i j).range) ∨ g = A.ext i ∨ g = (A.ext i)⁻¹) := by
  constructor
  · rintro (⟨j, x, hx⟩ | h | h)
    · refine Or.inl ⟨j, (e.piece i j).symm x, ?_⟩
      apply (e.group i).injective
      rw [e.incl_eq, MulEquiv.apply_symm_apply, hx]
    · exact Or.inr (Or.inl ((e.group i).injective (h.trans (e.external_eq i).symm)))
    · refine Or.inr (Or.inr ((e.group i).injective ?_))
      rw [map_inv, e.external_eq]
      exact h
  · rintro (⟨j, x, rfl⟩ | rfl | rfl)
    · exact Or.inl ⟨j, e.piece i j x, (e.incl_eq i j x).symm⟩
    · exact Or.inr (Or.inl (e.external_eq i))
    · exact Or.inr (Or.inr (by rw [map_inv, e.external_eq]))

/-- A marked equivalence induces a bijection `ExternalPinWord A ≃ ExternalPinWord B`. -/
def BarGroups.MarkedEquiv.mapExternalPinWord {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) : ExternalPinWord A ≃ ExternalPinWord B where
  toFun w := ⟨w.1, ⟨e.group w.1 w.2.val,
    (e.externalPinWord_pred_iff w.1 w.2.val).mpr w.2.property⟩⟩
  invFun w := ⟨w.1, ⟨(e.group w.1).symm w.2.val,
    (e.symm.externalPinWord_pred_iff w.1 w.2.val).mpr w.2.property⟩⟩
  left_inv w := by
    rcases w with ⟨i, ⟨g, hg⟩⟩
    ext <;> simp
  right_inv w := by
    rcases w with ⟨i, ⟨g, hg⟩⟩
    ext <;> simp

/-- `mapExternalPinWord` preserves the bar index. -/
theorem BarGroups.MarkedEquiv.mapExternalPinWord_fst {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (w : ExternalPinWord A) :
    (e.mapExternalPinWord w).1 = w.1 := rfl

/-- `mapExternalPinWord` acts by `e.group` on the underlying bar-group element. -/
theorem BarGroups.MarkedEquiv.mapExternalPinWord_val {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (w : ExternalPinWord A) :
    (e.mapExternalPinWord w).2.val = e.group w.1 w.2.val := rfl

/-- Finite generation of constituent groups transfers across `BarGroups.MarkedEquiv`. -/
theorem BarGroups.MarkedEquiv.piece_fg {A B : BarGroups} (e : BarGroups.MarkedEquiv A B)
    (i j : Fin 3) [Group.FG (A.piece i j)] : Group.FG (B.piece i j) :=
  Group.fg_of_surjective (f := (e.piece i j).toMonoidHom) (e.piece i j).surjective

/-- Finite generation of bar groups transfers across `BarGroups.MarkedEquiv`. -/
theorem BarGroups.MarkedEquiv.group_fg {A B : BarGroups} (e : BarGroups.MarkedEquiv A B)
    (i : Fin 3) [Group.FG (A.H i)] : Group.FG (B.H i) :=
  Group.fg_of_surjective (f := (e.group i).toMonoidHom) (e.group i).surjective

/-- `PolygonMatched` is preserved and reflected by pulling back along `BarGroups.MarkedEquiv`. -/
theorem PolygonMatched.transport_iff {A B : BarGroups} {K : Type}
    (e : BarGroups.MarkedEquiv A B) (τ : ∀ i, B.H i → K) (t : Fin 4 → K) :
    PolygonMatched A (fun i g => τ i (e.group i g)) t ↔ PolygonMatched B τ t := by
  constructor
  · intro h
    exact
      { p0 := ⟨by simpa only [e.selfA_eq] using h.p0.1,
               by simpa only [e.selfB_eq] using h.p0.2.1,
               by simpa only [e.external_eq] using h.p0.2.2⟩
        p1 := ⟨by simpa only [e.selfB_eq] using h.p1.1,
               by simpa only [e.external_eq] using h.p1.2⟩
        p2 := ⟨by simpa only [e.selfA_eq] using h.p2.1,
               by simpa only [e.selfA_eq] using h.p2.2⟩
        p3 := ⟨by simpa only [e.selfB_eq] using h.p3.1,
               by simpa only [e.external_eq] using h.p3.2⟩ }
  · intro h
    exact
      { p0 := ⟨by rw [e.selfA_eq]; exact h.p0.1,
               by rw [e.selfB_eq]; exact h.p0.2.1,
               by rw [e.external_eq]; exact h.p0.2.2⟩
        p1 := ⟨by rw [e.selfB_eq]; exact h.p1.1,
               by rw [e.external_eq]; exact h.p1.2⟩
        p2 := ⟨by rw [e.selfA_eq]; exact h.p2.1,
               by rw [e.selfA_eq]; exact h.p2.2⟩
        p3 := ⟨by rw [e.selfB_eq]; exact h.p3.1,
               by rw [e.external_eq]; exact h.p3.2⟩ }

/-- Postcomposing a polygon-matched class function by any map preserves `PolygonMatched`. -/
theorem PolygonMatched.map {B : BarGroups} {K L : Type} {τ : ∀ i, B.H i → K} {t : Fin 4 → K}
    (h : PolygonMatched B τ t) (f : K → L) :
    PolygonMatched B (fun i g => f (τ i g)) (f ∘ t) where
  p0 := ⟨congrArg f h.p0.1, congrArg f h.p0.2.1, congrArg f h.p0.2.2⟩
  p1 := ⟨congrArg f h.p1.1, congrArg f h.p1.2⟩
  p2 := ⟨congrArg f h.p2.1, congrArg f h.p2.2⟩
  p3 := ⟨congrArg f h.p3.1, congrArg f h.p3.2⟩

end MarkedEquivFunctoriality

/-! ### 2. Functorial transport of `MatchedPinData` and its rigidity/realizability properties -/

section MatchedPinDataTransport

variable {k : Type} [Field k] [CharZero k]

/-- Pull back a `MatchedPinData` along a marked equivalence `e : BarGroups.MarkedEquiv A B`,
composing each bar representation `ρ i` with `e.group i` and keeping all trace parameters,
matching equations, Jacobian rank, and density intact. -/
def MatchedPinData.transport {A B : BarGroups} (e : BarGroups.MarkedEquiv A B)
    (pin : MatchedPinData k B) : MatchedPinData k A where
  ρ i := (pin.ρ i).comp (e.group i).toMonoidHom
  c := pin.c
  h := pin.h
  C := pin.C
  H' := pin.H'
  x := pin.x
  y := pin.y
  X := pin.X
  Y := pin.Y
  Z := pin.Z
  eqs := pin.eqs
  matched := (PolygonMatched.transport_iff e (fun i g => (pin.ρ i g).val.trace)
    ![pin.x, pin.y, pin.X, pin.Y]).mpr pin.matched
  tr_c := by
    change (pin.ρ 0 (e.group 0 (A.selfA 0 * A.selfB 0))).val.trace = pin.c
    rw [map_mul, e.selfA_eq, e.selfB_eq]
    exact pin.tr_c
  tr_C := by
    change (pin.ρ 1 (e.group 1 (A.selfA 1 * A.selfB 1))).val.trace = pin.C
    rw [map_mul, e.selfA_eq, e.selfB_eq]
    exact pin.tr_C
  h_def := by
    change pin.h * (pin.c ^ 2 - 4) = (pin.ρ 0 (e.group 0 (A.long 0))).val.trace ^ 2 - 4
    rw [e.longitude_eq]
    exact pin.h_def
  H'_def := by
    change pin.H' * (pin.C ^ 2 - 4) = (pin.ρ 1 (e.group 1 (A.long 1))).val.trace ^ 2 - 4
    rw [e.longitude_eq]
    exact pin.H'_def
  Z_def := by
    change pin.Z = 2 * (pin.ρ 2 (e.group 2 (A.selfA 2 * A.selfB 2))).val.trace - pin.X * pin.x
    rw [map_mul, e.selfA_eq, e.selfB_eq]
    exact pin.Z_def
  generic := pin.generic
  regular_gluing i := by
    change (pin.ρ i.castSucc (e.group i.castSucc (A.gluingMeridian i))).val.trace ^ 2 ≠ 4
    rw [e.meridian_eq]
    exact pin.regular_gluing i
  dense_constituent i j hij P hP := by
    refine pin.dense_constituent i j hij P fun g => ?_
    have h1 := hP ((e.piece i j).symm g)
    change MvPolynomial.eval
      (fun ij => (pin.ρ i (e.group i (A.incl i j ((e.piece i j).symm g)))).val ij.1 ij.2) P = 0
      at h1
    rwa [e.incl_eq, MulEquiv.apply_symm_apply] at h1
  jacobian := pin.jacobian

/-- Transporting along the identity equivalence fixes `MatchedPinData`. -/
theorem MatchedPinData.transport_refl {A : BarGroups} (pin : MatchedPinData k A) :
    pin.transport (BarGroups.MarkedEquiv.refl A) = pin := by
  cases pin
  rfl

/-- Transport of `MatchedPinData` is contravariantly functorial under `MarkedEquiv.trans`. -/
theorem MatchedPinData.transport_trans {A B C : BarGroups}
    (e₁ : BarGroups.MarkedEquiv A B) (e₂ : BarGroups.MarkedEquiv B C)
    (pin : MatchedPinData k C) :
    pin.transport (e₁.trans e₂) = (pin.transport e₂).transport e₁ := by
  cases pin
  rfl

/-- Transporting along `e` and then `e.symm` recovers the original `MatchedPinData`. -/
theorem MatchedPinData.transport_symm_transport {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (pin : MatchedPinData k B) :
    (pin.transport e).transport e.symm = pin := by
  cases pin with
  | mk ρ c h C H' x y X Y Z eqs matched tr_c tr_C h_def H'_def Z_def generic reg dense jac =>
    simp only [MatchedPinData.transport]
    congr 1
    funext i
    ext g
    simp [BarGroups.MarkedEquiv.symm]

/-- `MatchedPinData.Rigid` transports across `BarGroups.MarkedEquiv`. -/
theorem MatchedPinData.Rigid.transport {A B : BarGroups} {pin : MatchedPinData k B}
    (hrigid : pin.Rigid) (e : BarGroups.MarkedEquiv A B) :
    (pin.transport e).Rigid := by
  intro L _ _ _ ρ' r t' bad s₀ hs₀ hρ' hreg hpin hm
  let ρB : ∀ i, B.H i →* SL₂ (AlgebraicClosure (RatFunc L)) :=
    fun i => (ρ' i).comp (e.group i).symm.toMonoidHom
  let rB : ∀ i, ExternalWord B i → RatFunc L :=
    fun i w => r i ((e.mapExternalWord i).symm w)
  have hconst := hrigid L ρB rB t' bad s₀ hs₀
    (fun i w => by
      simpa only [rB, ρB, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        e.eval_mapExternalWord_symm] using hρ' i ((e.mapExternalWord i).symm w))
    (fun i w a ha => hreg i ((e.mapExternalWord i).symm w) a ha)
    (fun i w => by
      have hp := hpin i ((e.mapExternalWord i).symm w)
      change (rB i w).eval (RingHom.id L) s₀ =
        algebraMap k L ((pin.ρ i (e.group i ((e.mapExternalWord i).symm w).eval)).val.trace ^ 2)
        at hp
      rwa [e.eval_mapExternalWord_symm, MulEquiv.apply_symm_apply] at hp)
    ((PolygonMatched.transport_iff e.symm (fun i g => (ρ' i g).val.trace ^ 2) t').mpr hm)
  intro i w
  simpa only [rB, Equiv.symm_apply_apply] using hconst i (e.mapExternalWord i w)

/-- `MatchedPinData.Rigid` is invariant under `BarGroups.MarkedEquiv`. -/
theorem MatchedPinData.rigid_transport_iff {A B : BarGroups} (e : BarGroups.MarkedEquiv A B)
    (pin : MatchedPinData k B) :
    (pin.transport e).Rigid ↔ pin.Rigid :=
  ⟨fun h => by simpa only [MatchedPinData.transport_symm_transport] using h.transport e.symm,
   fun h => h.transport e⟩

/-- `MatchedPinData.AffineRigid` transports across `BarGroups.MarkedEquiv`. -/
theorem MatchedPinData.AffineRigid.transport {A B : BarGroups} {pin : MatchedPinData k B}
    (hrigid : pin.AffineRigid) (e : BarGroups.MarkedEquiv A B) :
    (pin.transport e).AffineRigid := by
  intro L _ _ _ ρ' r t' s₀ hρ' hreg hpin hm
  let ρB : ∀ i, B.H i →* SL₂ (AlgebraicClosure (RatFunc L)) :=
    fun i => (ρ' i).comp (e.group i).symm.toMonoidHom
  let rB : ∀ i, ExternalWord B i → RatFunc L :=
    fun i w => r i ((e.mapExternalWord i).symm w)
  have hconst := hrigid L ρB rB t' s₀
    (fun i w => by
      simpa only [rB, ρB, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        e.eval_mapExternalWord_symm] using hρ' i ((e.mapExternalWord i).symm w))
    (fun i w a => hreg i ((e.mapExternalWord i).symm w) a)
    (fun i w => by
      have hp := hpin i ((e.mapExternalWord i).symm w)
      change (rB i w).eval (RingHom.id L) s₀ =
        algebraMap k L ((pin.ρ i (e.group i ((e.mapExternalWord i).symm w).eval)).val.trace ^ 2)
        at hp
      rwa [e.eval_mapExternalWord_symm, MulEquiv.apply_symm_apply] at hp)
    ((PolygonMatched.transport_iff e.symm (fun i g => (ρ' i g).val.trace ^ 2) t').mpr hm)
  intro i w
  simpa only [rB, Equiv.symm_apply_apply] using hconst i (e.mapExternalWord i w)

/-- `MatchedPinData.AffineRigid` is invariant under `BarGroups.MarkedEquiv`. -/
theorem MatchedPinData.affineRigid_transport_iff {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (pin : MatchedPinData k B) :
    (pin.transport e).AffineRigid ↔ pin.AffineRigid :=
  ⟨fun h => by simpa only [MatchedPinData.transport_symm_transport] using h.transport e.symm,
   fun h => h.transport e⟩

/-- `MatchedPinData.Realizable` transports across `BarGroups.MarkedEquiv`. -/
theorem MatchedPinData.Realizable.transport {A B : BarGroups} {pin : MatchedPinData k B}
    (hreal : pin.Realizable) (e : BarGroups.MarkedEquiv A B) :
    (pin.transport e).Realizable := by
  intro L _ _ C _ u R _ _ χ t hm s₀ hpin
  let uB : ∀ i, B.H i →* SL₂ C := fun i => (u i).comp (e.group i).symm.toMonoidHom
  have htrB (i : Fin 3) (w : ExternalWord B i) :
      Characters.MatchedPoint.externalTraces uB ⟨i, w⟩ =
        Characters.MatchedPoint.externalTraces u ⟨i, (e.mapExternalWord i).symm w⟩ := by
    simp only [Characters.MatchedPoint.externalTraces, uB, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, e.eval_mapExternalWord_symm]
  have hrange :
      Set.range (fun p => Characters.MatchedPoint.externalTraces uB p ^ 2) =
        Set.range (fun p => Characters.MatchedPoint.externalTraces u p ^ 2) := by
    ext x
    constructor
    · rintro ⟨⟨i, w⟩, rfl⟩
      exact ⟨⟨i, (e.mapExternalWord i).symm w⟩, (congrArg (· ^ 2) (htrB i w)).symm⟩
    · rintro ⟨⟨i, w⟩, rfl⟩
      refine ⟨⟨i, e.mapExternalWord i w⟩, ?_⟩
      dsimp only
      rw [htrB, Equiv.symm_apply_apply]
  have hsub :
      SweepAlgebra.squareAlgebra (R := R) (Characters.MatchedPoint.externalTraces uB) =
        SweepAlgebra.squareAlgebra (R := R) (Characters.MatchedPoint.externalTraces u) := by
    simp only [SweepAlgebra.squareAlgebra, hrange]
  let eqAlg := Subalgebra.equivOfEq _ _ hsub
  have heqSym (i : Fin 3) (w : ExternalWord B i) :
      eqAlg (Characters.MatchedPoint.squareSymbol uB R i w) =
        Characters.MatchedPoint.squareSymbol u R i ((e.mapExternalWord i).symm w) := by
    apply Subtype.ext
    change Characters.MatchedPoint.externalTraces uB ⟨i, w⟩ ^ 2 =
      Characters.MatchedPoint.externalTraces u ⟨i, (e.mapExternalWord i).symm w⟩ ^ 2
    rw [htrB]
  let χB : SweepAlgebra.squareAlgebra (R := R) (Characters.MatchedPoint.externalTraces uB) →+*
      RatFunc L := χ.comp eqAlg.toAlgHom.toRingHom
  have hmB : PolygonMatched B (fun i g => Characters.SL2.tr (uB i g) ^ 2) t :=
    (PolygonMatched.transport_iff e.symm (fun i g => Characters.SL2.tr (u i g) ^ 2) t).mpr hm
  have hpinB (i : Fin 3) (w : ExternalWord B i) :
      (χB (Characters.MatchedPoint.squareSymbol uB R i w)).eval (RingHom.id L) s₀ =
        algebraMap k L (Characters.SL2.tr (pin.ρ i w.eval) ^ 2) := by
    change (χ (eqAlg (Characters.MatchedPoint.squareSymbol uB R i w))).eval (RingHom.id L) s₀ = _
    rw [heqSym]
    have hp := hpin i ((e.mapExternalWord i).symm w)
    change (χ (Characters.MatchedPoint.squareSymbol u R i ((e.mapExternalWord i).symm w))).eval
        (RingHom.id L) s₀ =
      algebraMap k L (Characters.SL2.tr
        (pin.ρ i (e.group i ((e.mapExternalWord i).symm w).eval)) ^ 2) at hp
    rwa [e.eval_mapExternalWord_symm, MulEquiv.apply_symm_apply] at hp
  obtain ⟨ρB, t', hm', hρB⟩ := hreal L C uB R χB t hmB s₀ hpinB
  refine ⟨fun i => (ρB i).comp (e.group i).toMonoidHom, t',
    (PolygonMatched.transport_iff e (fun i g => Characters.SL2.tr (ρB i g) ^ 2) t').mpr hm',
    fun i w => ?_⟩
  have h1 := hρB i (e.mapExternalWord i w)
  change Characters.SL2.tr (ρB i (e.mapExternalWord i w).eval) ^ 2 =
    algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L))
      (χ (eqAlg (Characters.MatchedPoint.squareSymbol uB R i (e.mapExternalWord i w)))) at h1
  rw [e.eval_mapExternalWord, heqSym, Equiv.symm_apply_apply] at h1
  exact h1

/-- `MatchedPinData.Realizable` is invariant under `BarGroups.MarkedEquiv`. -/
theorem MatchedPinData.realizable_transport_iff {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (pin : MatchedPinData k B) :
    (pin.transport e).Realizable ↔ pin.Realizable :=
  ⟨fun h => by simpa only [MatchedPinData.transport_symm_transport] using h.transport e.symm,
   fun h => h.transport e⟩

/-- Whole-bar Zariski density on `A` for a pin transported along `BarGroups.MarkedEquiv A B`. -/
theorem MatchedPinData.dense_transport {A B : BarGroups} (e : BarGroups.MarkedEquiv A B)
    (pin : MatchedPinData k B) (i : Fin 3) (P : MvPolynomial (Fin 2 × Fin 2) k)
    (h : ∀ g, MvPolynomial.eval (fun ij => ((pin.transport e).ρ i g).val ij.1 ij.2) P = 0) :
    ∀ M : SL₂ k, MvPolynomial.eval (fun ij => M.val ij.1 ij.2) P = 0 :=
  (pin.transport e).dense i P h

/-- Tangent differentials of the four polygon traces on `A` for a transported pin. -/
theorem MatchedPinData.exists_tangent_transport {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (pin : MatchedPinData k B) (v : Fin 4) :
    ∃ ξ : Fin 5 → k,
      (matchingJacobian (pin.transport e).c (pin.transport e).h (pin.transport e).C
        (pin.transport e).H' (pin.transport e).x (pin.transport e).y (pin.transport e).X
        (pin.transport e).Y (pin.transport e).Z).mulVec ξ = 0 ∧ ξ v.castSucc ≠ 0 :=
  (pin.transport e).exists_tangent v

end MatchedPinDataTransport

/-! ### 3. Base change / scalar extension of `MatchedPinData` -/

section MatchedPinDataBaseChange

private theorem matchingEquations_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    {c h C H' x y X Y Z : K} (heq : MatchingEquations c h C H' x y X Y Z) :
    MatchingEquations (f c) (f h) (f C) (f H') (f x) (f y) (f X) (f Y) (f Z) where
  first := by
    have h1 := congrArg f heq.first
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using h1
  second := by
    have h2 := congrArg f heq.second
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using h2
  fricke := by
    have h3 := congrArg f heq.fricke
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using h3

private theorem matchingJacobian_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    (c h C H' x y X Y Z : K) :
    matchingJacobian (f c) (f h) (f C) (f H') (f x) (f y) (f X) (f Y) (f Z) =
      (matchingJacobian c h C H' x y X Y Z).map f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matchingJacobian, map_sub, map_mul, map_neg, map_pow, map_ofNat]

private theorem matrix_rank_map_eq_three {K L : Type} [Field K] [Field L] (f : K →+* L)
    (M : Matrix (Fin 3) (Fin 4) K) (hM : M.rank = 3) :
    (M.map f).rank = 3 := by
  have hr : Module.finrank K (LinearMap.range M.mulVecLin) = Module.finrank K (Fin 3 → K) := by
    rw [Matrix.finrank_range_mulVecLin, hM]
    simp
  have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hr
  have hex : ∀ j : Fin 3, ∃ v : Fin 4 → K, M.mulVec v = Pi.single j 1 := fun j => by
    have hmem : Pi.single j (1 : K) ∈ LinearMap.range M.mulVecLin := by
      rw [htop]
      trivial
    exact hmem
  choose v hv using hex
  let N : Matrix (Fin 4) (Fin 3) K := Matrix.of fun i j => v j i
  have hMN : M * N = 1 := by
    ext i j
    have hij := congrFun (hv j) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, N, Matrix.of_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hij
  have hMNf : M.map f * N.map f = 1 := by
    ext i j
    have hij := congrArg f (congrFun (congrFun hMN i) j)
    simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul,
      apply_ite f, map_one, map_zero] using hij
  have hle : (M.map f).rank ≤ 3 := by
    simpa using (M.map f).rank_le_card_height
  have hge : 3 ≤ (M.map f).rank := calc
    3 = (1 : Matrix (Fin 3) (Fin 3) L).rank := by
      rw [Matrix.rank_one, Fintype.card_fin]
    _ = (M.map f * N.map f).rank := by rw [hMNf]
    _ ≤ (M.map f).rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm hle hge

private theorem trace_map_sl2 {K L : Type} [Field K] [Field L] (f : K →+* L) (A : SL₂ K) :
    ((Matrix.SpecialLinearGroup.map f A).val).trace = f A.val.trace := by
  change (A.val.map f).trace = f A.val.trace
  exact (AddMonoidHom.map_trace f.toAddMonoidHom A.val).symm

/-- Base change of a `MatchedPinData` along any field homomorphism `f : K →+* L`. -/
def MatchedPinData.baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} (pin : MatchedPinData K B) (f : K →+* L) : MatchedPinData L B where
  ρ i := (Matrix.SpecialLinearGroup.map f).comp (pin.ρ i)
  c := f pin.c
  h := f pin.h
  C := f pin.C
  H' := f pin.H'
  x := f pin.x
  y := f pin.y
  X := f pin.X
  Y := f pin.Y
  Z := f pin.Z
  eqs := matchingEquations_map f pin.eqs
  matched := by
    have hm := pin.matched.map f
    have hfun : (fun i g => ((Matrix.SpecialLinearGroup.map f) (pin.ρ i g)).val.trace) =
        (fun i g => f (pin.ρ i g).val.trace) := by
      funext i g
      exact trace_map_sl2 f (pin.ρ i g)
    have hvec : f ∘ ![pin.x, pin.y, pin.X, pin.Y] = ![f pin.x, f pin.y, f pin.X, f pin.Y] := by
      funext i
      fin_cases i <;> rfl
    simpa only [MonoidHom.comp_apply, hfun, hvec] using hm
  tr_c := by
    change ((Matrix.SpecialLinearGroup.map f) (pin.ρ 0 (B.selfA 0 * B.selfB 0))).val.trace = f pin.c
    rw [trace_map_sl2, pin.tr_c]
  tr_C := by
    change ((Matrix.SpecialLinearGroup.map f) (pin.ρ 1 (B.selfA 1 * B.selfB 1))).val.trace = f pin.C
    rw [trace_map_sl2, pin.tr_C]
  h_def := by
    change f pin.h * (f pin.c ^ 2 - 4) =
      ((Matrix.SpecialLinearGroup.map f) (pin.ρ 0 (B.long 0))).val.trace ^ 2 - 4
    rw [trace_map_sl2]
    have h1 := congrArg f pin.h_def
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using h1
  H'_def := by
    change f pin.H' * (f pin.C ^ 2 - 4) =
      ((Matrix.SpecialLinearGroup.map f) (pin.ρ 1 (B.long 1))).val.trace ^ 2 - 4
    rw [trace_map_sl2]
    have h1 := congrArg f pin.H'_def
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using h1
  Z_def := by
    change f pin.Z =
      2 * ((Matrix.SpecialLinearGroup.map f) (pin.ρ 2 (B.selfA 2 * B.selfB 2))).val.trace -
        f pin.X * f pin.x
    rw [trace_map_sl2]
    have h1 := congrArg f pin.Z_def
    simpa only [map_sub, map_mul, map_ofNat] using h1
  generic :=
    ⟨fun h => pin.generic.1 (f.injective (by simpa only [map_pow, map_ofNat] using h)),
     (map_ne_zero f).mpr pin.generic.2.1,
     fun h => pin.generic.2.2.1 (f.injective (by simpa only [map_pow, map_ofNat] using h)),
     (map_ne_zero f).mpr pin.generic.2.2.2⟩
  regular_gluing i := by
    change
      ((Matrix.SpecialLinearGroup.map f) (pin.ρ i.castSucc (B.gluingMeridian i))).val.trace ^ 2 ≠ 4
    rw [trace_map_sl2]
    intro h
    exact pin.regular_gluing i (f.injective (by simpa only [map_pow, map_ofNat] using h))
  dense_constituent i j hij P hP := by
    let : Algebra K L := f.toAlgebra
    exact Characters.Marking.sl2_zariski_dense_extendScalars (L := L)
      ((pin.ρ i).comp (B.incl i j)) (pin.dense_constituent i j hij) P hP
  jacobian v := by
    rw [matchingJacobian_map]
    set J := matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z
    have hsub : (J.map f).submatrix id (Fin.succAbove v.castSucc) =
        (J.submatrix id (Fin.succAbove v.castSucc)).map f := by
      ext a b
      rfl
    rw [hsub]
    exact matrix_rank_map_eq_three f _ (pin.jacobian v)

/-- Scalar extension of `MatchedPinData K B` to any `K`-algebra field `L`. -/
abbrev MatchedPinData.extendScalars {K : Type} [Field K] [CharZero K] {B : BarGroups}
    (pin : MatchedPinData K B) (L : Type) [Field L] [CharZero L] [Algebra K L] :
    MatchedPinData L B :=
  pin.baseChange (algebraMap K L)

/-- Base change commutes with functorial transport along `BarGroups.MarkedEquiv`. -/
theorem MatchedPinData.baseChange_transport {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] {A B : BarGroups} (e : BarGroups.MarkedEquiv A B)
    (pin : MatchedPinData K B) (f : K →+* L) :
    (pin.transport e).baseChange f = (pin.baseChange f).transport e := by
  cases pin
  rfl

/-- `MatchedPinData.Rigid` is preserved by base change along any field homomorphism
`f : K →+* K'`. -/
theorem MatchedPinData.Rigid.baseChange {K K' : Type} [Field K] [CharZero K]
    [Field K'] [CharZero K'] {B : BarGroups} {pin : MatchedPinData K B}
    (hrigid : pin.Rigid) (f : K →+* K') :
    (pin.baseChange f).Rigid := by
  intro L _ _ _ ρ' r t' bad s₀ hs₀ hρ' hreg hpin hm
  let : Algebra K L := ((algebraMap K' L).comp f).toAlgebra
  refine hrigid L ρ' r t' bad s₀ hs₀ hρ' hreg (fun i w => ?_) hm
  have hp := hpin i w
  change (r i w).eval (RingHom.id L) s₀ =
    algebraMap K' L (((Matrix.SpecialLinearGroup.map f) (pin.ρ i w.eval)).val.trace ^ 2) at hp
  rw [trace_map_sl2, ← map_pow] at hp
  exact hp

/-- `MatchedPinData.Rigid` extends automatically to any `K`-algebra field `K'`. -/
theorem MatchedPinData.Rigid.extendScalars {K K' : Type} [Field K] [CharZero K]
    [Field K'] [CharZero K'] [Algebra K K'] {B : BarGroups} {pin : MatchedPinData K B}
    (hrigid : pin.Rigid) :
    (pin.extendScalars K').Rigid :=
  hrigid.baseChange (algebraMap K K')

/-- `MatchedPinData.AffineRigid` is preserved by base change along any field homomorphism
`f : K →+* K'`. -/
theorem MatchedPinData.AffineRigid.baseChange {K K' : Type} [Field K] [CharZero K]
    [Field K'] [CharZero K'] {B : BarGroups} {pin : MatchedPinData K B}
    (hrigid : pin.AffineRigid) (f : K →+* K') :
    (pin.baseChange f).AffineRigid := by
  intro L _ _ _ ρ' r t' s₀ hρ' hreg hpin hm
  let : Algebra K L := ((algebraMap K' L).comp f).toAlgebra
  refine hrigid L ρ' r t' s₀ hρ' hreg (fun i w => ?_) hm
  have hp := hpin i w
  change (r i w).eval (RingHom.id L) s₀ =
    algebraMap K' L (((Matrix.SpecialLinearGroup.map f) (pin.ρ i w.eval)).val.trace ^ 2) at hp
  rw [trace_map_sl2, ← map_pow] at hp
  exact hp

/-- `MatchedPinData.AffineRigid` extends automatically to any `K`-algebra field `K'`. -/
theorem MatchedPinData.AffineRigid.extendScalars {K K' : Type} [Field K] [CharZero K]
    [Field K'] [CharZero K'] [Algebra K K'] {B : BarGroups} {pin : MatchedPinData K B}
    (hrigid : pin.AffineRigid) :
    (pin.extendScalars K').AffineRigid :=
  hrigid.baseChange (algebraMap K K')

/-- `MatchedPinData.Realizable` is preserved by base change along any field homomorphism
`f : K →+* K'`. -/
theorem MatchedPinData.Realizable.baseChange {K K' : Type} [Field K] [CharZero K]
    [Field K'] [CharZero K'] {B : BarGroups} {pin : MatchedPinData K B}
    (hreal : pin.Realizable) (f : K →+* K') :
    (pin.baseChange f).Realizable := by
  intro L _ _ A _ u R _ _ χ t hm s₀ hpin
  let : Algebra K L := ((algebraMap K' L).comp f).toAlgebra
  refine hreal L A u R χ t hm s₀ (fun i e => ?_)
  have hp := hpin i e
  change (χ (Characters.MatchedPoint.squareSymbol u R i e)).eval (RingHom.id L) s₀ =
    algebraMap K' L (((Matrix.SpecialLinearGroup.map f) (pin.ρ i e.eval)).val.trace ^ 2) at hp
  rw [trace_map_sl2, ← map_pow] at hp
  exact hp

/-- `MatchedPinData.Realizable` extends automatically to any `K`-algebra field `K'`. -/
theorem MatchedPinData.Realizable.extendScalars {K K' : Type} [Field K] [CharZero K]
    [Field K'] [CharZero K'] [Algebra K K'] {B : BarGroups} {pin : MatchedPinData K B}
    (hreal : pin.Realizable) :
    (pin.extendScalars K').Realizable :=
  hreal.baseChange (algebraMap K K')

end MatchedPinDataBaseChange

/-! ### 4. Transport and base change of markings, pins, and page loops -/

section MarkingAndLoopsTransport

variable {k : Type} [Field k] [CharZero k]

/-- Transport a `MarkedBarSpace A i` forward along `e : BarGroups.MarkedEquiv A B`, keeping the
underlying 3-manifold `space` identical. -/
noncomputable def MarkedBarSpace.transport {A B : BarGroups} {i : Fin 3}
    (e : BarGroups.MarkedEquiv A B) (m : MarkedBarSpace A i) : MarkedBarSpace B i where
  space := m.space
  groupEquiv := m.groupEquiv.trans (e.group i)
  selfA_eq := by
    change e.group i (m.groupEquiv (m.space.cuffClass 0)) = B.selfA i
    rw [m.selfA_eq, e.selfA_eq]
  selfB_eq := by
    change e.group i (m.groupEquiv (m.space.cuffClass 1)) = B.selfB i
    rw [m.selfB_eq, e.selfB_eq]
  external_eq := by
    change e.group i (m.groupEquiv (m.space.cuffClass 2)) = B.ext i
    rw [m.external_eq, e.external_eq]

/-- Transporting a `MarkedBarSpace` along `e.symm` and then `e` recovers the original marking. -/
theorem MarkedBarSpace.transport_symm_transport {A B : BarGroups} {i : Fin 3}
    (e : BarGroups.MarkedEquiv A B) (m : MarkedBarSpace B i) :
    (m.transport e.symm).transport e = m := by
  cases m with
  | mk space groupEquiv selfA_eq selfB_eq external_eq =>
    simp only [MarkedBarSpace.transport]
    congr 1
    ext x
    change e.group i ((e.group i).symm (groupEquiv x)) = groupEquiv x
    exact MulEquiv.apply_symm_apply (e.group i) (groupEquiv x)

/-- Transport a `NarrowMarking` on bar `i` of `B` back along `e : BarGroups.MarkedEquiv A B`,
keeping the same Heegaard splitting and embedded pants on `M.bar.space`. -/
noncomputable def NarrowMarking.transport {A B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* SL₂ k} (e : BarGroups.MarkedEquiv A B) (M : NarrowMarking B i ρ) :
    NarrowMarking A i (ρ.comp (e.group i).toMonoidHom) where
  genus := M.genus
  two_le_genus := M.two_le_genus
  word v := (e.group i).symm (M.word v)
  word_zero := by rw [M.word_zero, map_one]
  generates := by
    have hrange : Set.range (fun v => (e.group i).symm (M.word v)) =
        ((e.group i).symm.toMonoidHom : B.H i → A.H i) '' Set.range M.word := by
      ext x
      simp
    rw [hrange, ← MonoidHom.map_closure, M.generates,
      Subgroup.map_top_of_surjective _ (e.group i).symm.surjective]
  edge := M.edge
  pants := M.pants
  triangle := M.triangle
  two_faces := M.two_faces
  bar := M.bar.transport e.symm
  splitting := M.splitting
  embeddedPants := M.embeddedPants
  cuffClass_eq c := by
    change (e.group i).symm (M.bar.groupEquiv (M.embeddedPants.cuffClass c)) =
      (e.group i).symm (M.word (M.edge c).1) * ((e.group i).symm (M.word (M.edge c).2))⁻¹
    rw [M.cuffClass_eq, map_mul, map_inv]
  narrow c := by
    obtain ⟨j, g, x, hx⟩ := M.narrow c
    refine ⟨j, (e.group i).symm g, (e.piece i j).symm x, ?_⟩
    apply (e.group i).injective
    rw [e.incl_eq, MulEquiv.apply_symm_apply, map_mul, map_mul, map_mul, map_inv, map_inv,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hx
  independent P r hr d hd := by
    refine M.independent P r (fun t => ?_) d hd
    have hrt := hr t
    refine ⟨hrt.1, ?_⟩
    have hword :
        (ρ.comp (e.group i).toMonoidHom)
          ((e.group i).symm (M.word (M.edge (M.pants P t)).1) *
            ((e.group i).symm (M.word (M.edge (M.pants P t)).2))⁻¹) =
          ρ (M.word (M.edge (M.pants P t)).1 * (M.word (M.edge (M.pants P t)).2)⁻¹) := by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv,
        MulEquiv.apply_symm_apply]
    simpa only [hword] using hrt.2

/-- Base change of a `NarrowMarking` along any field homomorphism `f : K →+* L`, preserving the
underlying `MarkedBarSpace`, splitting, and embedded pants definitionally. -/
def NarrowMarking.baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SL₂ K} (f : K →+* L)
    (M : NarrowMarking B i ρ) :
    NarrowMarking B i ((Matrix.SpecialLinearGroup.map f).comp ρ) where
  genus := M.genus
  two_le_genus := M.two_le_genus
  word := M.word
  word_zero := M.word_zero
  generates := M.generates
  edge := M.edge
  pants := M.pants
  triangle := M.triangle
  two_faces := M.two_faces
  bar := M.bar
  splitting := M.splitting
  embeddedPants := M.embeddedPants
  cuffClass_eq := M.cuffClass_eq
  narrow := M.narrow
  independent P r hr d hd := by
    let : Algebra K (AlgebraicClosure L) := ((algebraMap L (AlgebraicClosure L)).comp f).toAlgebra
    let φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
    have hlift : ∀ t : Fin 3, ∃ s : AlgebraicClosure K,
        φ s = r t ∧ s ≠ 0 ∧
        s + s⁻¹ = algebraMap K (AlgebraicClosure K)
          ((ρ (M.word (M.edge (M.pants P t)).1 *
            (M.word (M.edge (M.pants P t)).2)⁻¹)).val.trace ^ 2 - 2) := by
      intro t
      set τ : K := (ρ (M.word (M.edge (M.pants P t)).1 *
        (M.word (M.edge (M.pants P t)).2)⁻¹)).val.trace ^ 2 - 2
      set a : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) τ
      obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_root
        (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1) (by
          have hdeg : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 :
              Polynomial (AlgebraicClosure K)).degree = 2 := by compute_degree!
          rw [hdeg]
          norm_num)
      have hs₀_eq : s₀ ^ 2 - a * s₀ + 1 = 0 := by simpa using hs₀
      have hs₀_ne : s₀ ≠ 0 := by
        rintro rfl
        simp at hs₀_eq
      have hs₀_sum : s₀ + s₀⁻¹ = a := by
        field_simp [hs₀_ne]
        linear_combination hs₀_eq
      have hr_sum : r t + (r t)⁻¹ = φ a := by
        have h1 := (hr t).2
        have htr : ((Matrix.SpecialLinearGroup.map f)
            (ρ (M.word (M.edge (M.pants P t)).1 *
              (M.word (M.edge (M.pants P t)).2)⁻¹))).val.trace ^ 2 - 2 = f τ := by
          rw [trace_map_sl2]
          simp [τ, map_sub, map_pow, map_ofNat]
        rw [MonoidHom.comp_apply, htr] at h1
        exact h1.trans (φ.commutes τ).symm
      have hquad : (r t - φ s₀) * (r t - (φ s₀)⁻¹) = 0 := by
        have hφs : φ s₀ ≠ 0 := (map_ne_zero φ).mpr hs₀_ne
        have hφsum : φ s₀ + (φ s₀)⁻¹ = φ a := by
          rw [← map_inv₀, ← map_add, hs₀_sum]
        have hrt_ne := (hr t).1
        have hr_quad : r t ^ 2 - φ a * r t + 1 = 0 := by
          have := congrArg (· * r t) hr_sum
          field_simp [hrt_ne] at this
          linear_combination this
        have hmul : (r t - φ s₀) * (r t - (φ s₀)⁻¹) =
            r t ^ 2 - (φ s₀ + (φ s₀)⁻¹) * r t + φ s₀ * (φ s₀)⁻¹ := by ring
        rw [hmul, hφsum, mul_inv_cancel₀ hφs]
        exact hr_quad
      rcases mul_eq_zero.mp hquad with h | h
      · exact ⟨s₀, (sub_eq_zero.mp h).symm, hs₀_ne, hs₀_sum⟩
      · refine ⟨s₀⁻¹, ?_, inv_ne_zero hs₀_ne, by rw [inv_inv, add_comm]; exact hs₀_sum⟩
        rw [map_inv₀]
        exact (sub_eq_zero.mp h).symm
    choose s hsφ hs0 hssum using hlift
    intro halg
    refine M.independent P s (fun t => ⟨hs0 t, hssum t⟩) d hd ?_
    have hprod : φ (∏ t, s t ^ d t) = ∏ t, r t ^ d t := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [map_zpow₀, hsφ t]
    rw [← hprod] at halg
    obtain ⟨p, hp0, hpeval⟩ := halg
    refine ⟨p, hp0, ?_⟩
    have hφq : (φ.toRingHom.comp (algebraMap ℚ (AlgebraicClosure K))) =
        algebraMap ℚ (AlgebraicClosure L) := Subsingleton.elim _ _
    apply φ.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hφq]
    simpa [Polynomial.aeval_def] using hpeval

/-- Transport a full `MatchedPin k B` along `e : BarGroups.MarkedEquiv A B`. -/
noncomputable def MatchedPin.transport {A B : BarGroups} (e : BarGroups.MarkedEquiv A B)
    (pin : MatchedPin k B) : MatchedPin k A where
  toMatchedPinData := pin.toMatchedPinData.transport e
  affineRigid := pin.affineRigid.transport e
  marking i := (pin.marking i).transport e

/-- Base change of a full `MatchedPin K B` along any field homomorphism `f : K →+* L`. -/
def MatchedPin.baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} (f : K →+* L) (pin : MatchedPin K B) : MatchedPin L B where
  toMatchedPinData := pin.toMatchedPinData.baseChange f
  affineRigid := pin.affineRigid.baseChange f
  marking i := (pin.marking i).baseChange f

/-- Transport `BasedPageLoops` along `BarGroups.MarkedEquiv`. The page basepoints and basing tails
are definitionally unchanged. -/
def BasedPageLoops.transport {A B : BarGroups} {pin : MatchedPin k B}
    (e : BarGroups.MarkedEquiv A B) (D : BasedPageLoops pin) :
    BasedPageLoops (pin.transport e) where
  base := D.base
  tail := D.tail

/-- Transporting `BasedPageLoops` pulls back `read` along `(e.group i).symm`. -/
theorem BasedPageLoops.read_transport {A B : BarGroups} {pin : MatchedPin k B}
    (e : BarGroups.MarkedEquiv A B) (D : BasedPageLoops pin) (i : Fin 3)
    (p : Path (D.base i) (D.base i)) :
    (D.transport e).read i p = (e.group i).symm (D.read i p) :=
  rfl

/-- Bijection between `D.Words` and `(D.transport e).Words`. -/
def BasedPageLoops.mapWords {A B : BarGroups} {pin : MatchedPin k B}
    (e : BarGroups.MarkedEquiv A B) (D : BasedPageLoops pin) :
    D.Words ≃ (D.transport e).Words where
  toFun w := ⟨w.1, ⟨w.2.val, by
    rcases w.2.property with h2 | ⟨g, hg, hconj⟩
    · exact Or.inl h2
    · obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      refine Or.inr ⟨(e.group w.1).symm g,
        (e.symm.externalPinWord_pred_iff w.1 g).mpr hg,
        isConj_iff.mpr ⟨(e.group w.1).symm c, ?_⟩⟩
      change (e.group w.1).symm c * (e.group w.1).symm (D.read w.1 w.2.val) *
          ((e.group w.1).symm c)⁻¹ = (e.group w.1).symm g
      rw [← map_inv, ← map_mul, ← map_mul, hc]⟩⟩
  invFun w := ⟨w.1, ⟨w.2.val, by
    rcases w.2.property with h2 | ⟨g, hg, hconj⟩
    · exact Or.inl h2
    · obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      refine Or.inr ⟨e.group w.1 g, (e.externalPinWord_pred_iff w.1 g).mpr hg,
        isConj_iff.mpr ⟨e.group w.1 c, ?_⟩⟩
      have h1 : e.group w.1 (c * (e.group w.1).symm (D.read w.1 w.2.val) * c⁻¹) =
          e.group w.1 g := congrArg (e.group w.1) hc
      simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using h1⟩⟩
  left_inv w := by
    rcases w with ⟨i, ⟨p, hp⟩⟩
    rfl
  right_inv w := by
    rcases w with ⟨i, ⟨p, hp⟩⟩
    rfl

/-- Transporting `BasedPageLoops` preserves `atPin` on every page word. -/
theorem BasedPageLoops.atPin_transport {A B : BarGroups} {pin : MatchedPin k B}
    (e : BarGroups.MarkedEquiv A B) (D : BasedPageLoops pin) (w : D.Words) :
    (D.transport e).atPin (D.mapWords e w) = D.atPin w := by
  change (pin.ρ w.1 (e.group w.1 ((e.group w.1).symm (D.read w.1 w.2.val)))).val.trace ^ 2 =
    (pin.ρ w.1 (D.read w.1 w.2.val)).val.trace ^ 2
  rw [MulEquiv.apply_symm_apply]

/-- Base change of `BasedPageLoops` along a field homomorphism `f : K →+* L`. -/
def BasedPageLoops.baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} {pin : MatchedPin K B} (f : K →+* L) (D : BasedPageLoops pin) :
    BasedPageLoops (pin.baseChange f) where
  base := D.base
  tail := D.tail

/-- Base change of `BasedPageLoops` leaves `read` definitionally unchanged. -/
theorem BasedPageLoops.read_baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} {pin : MatchedPin K B} (f : K →+* L) (D : BasedPageLoops pin)
    (i : Fin 3) (p : Path (D.base i) (D.base i)) :
    (D.baseChange f).read i p = D.read i p :=
  rfl

/-- Base change of `BasedPageLoops` applies `f` to every pin value `atPin`. -/
theorem BasedPageLoops.atPin_baseChange {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} {pin : MatchedPin K B} (f : K →+* L) (D : BasedPageLoops pin) (w : D.Words) :
    (D.baseChange f).atPin w = f (D.atPin w) := by
  change ((Matrix.SpecialLinearGroup.map f) (pin.ρ w.1 (D.read w.1 w.2.val))).val.trace ^ 2 =
    f ((pin.ρ w.1 (D.read w.1 w.2.val)).val.trace ^ 2)
  rw [trace_map_sl2, map_pow]

end MarkingAndLoopsTransport

/-! ### 5. Conjugacy invariance of `BasedPageLoops.atPin` and external-word correspondence -/

section PageLoopsExternal

variable {k : Type} [Field k] [CharZero k]

/-- Conjugate elements in a group have equal trace under any `SL₂` representation. -/
theorem sl2_trace_eq_of_isConj {G : Type*} [Group G] {K : Type} [Field K]
    (ρ : G →* SL₂ K) {g h : G} (hc : IsConj g h) :
    (ρ g).val.trace = (ρ h).val.trace := by
  obtain ⟨u, hu⟩ := hc
  have hsem : (ρ u.val).val * (ρ g).val = (ρ h).val * (ρ u.val).val := by
    have hmul : u.val * g = h * u.val := hu
    simpa only [map_mul, Matrix.SpecialLinearGroup.coe_mul] using
      congrArg (fun x => (ρ x).val) hmul
  have hconj : (ρ h).val = (ρ u.val).val * (ρ g).val * (ρ (u.val)⁻¹).val := by
    calc (ρ h).val = (ρ h).val * ((ρ u.val).val * (ρ (u.val)⁻¹).val) := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
            Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      _ = ((ρ h).val * (ρ u.val).val) * (ρ (u.val)⁻¹).val := by rw [Matrix.mul_assoc]
      _ = (ρ u.val).val * (ρ g).val * (ρ (u.val)⁻¹).val := by rw [← hsem]
  rw [hconj, Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- The trace of an inverse in `SL₂` equals the trace of the matrix. -/
theorem sl2_trace_inv {K : Type} [Field K] (A : SL₂ K) :
    (A⁻¹).val.trace = A.val.trace := by
  have hinv : (A⁻¹).val = A.val⁻¹ := by
    have h1 : A.val * (A⁻¹).val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    exact Matrix.inv_eq_right_inv h1 |>.symm
  rw [hinv, inv_eq_adjugate_of_det_eq_one A.det_coe]
  simp [Matrix.trace_fin_two]
  ring

/-- `BasedPageLoops.atPin` is invariant under conjugation of the read bar-group element. -/
theorem BasedPageLoops.atPin_eq_of_isConj {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) {i : Fin 3} {p₁ p₂ : Path (D.base i) (D.base i)}
    (h₁ : i = 2 ∨ ∃ w : B.H i,
      ((∃ j, w ∈ (B.incl i j).range) ∨ w = B.ext i ∨ w = (B.ext i)⁻¹) ∧ IsConj (D.read i p₁) w)
    (h₂ : i = 2 ∨ ∃ w : B.H i,
      ((∃ j, w ∈ (B.incl i j).range) ∨ w = B.ext i ∨ w = (B.ext i)⁻¹) ∧ IsConj (D.read i p₂) w)
    (hconj : IsConj (D.read i p₁) (D.read i p₂)) :
    D.atPin ⟨i, ⟨p₁, h₁⟩⟩ = D.atPin ⟨i, ⟨p₂, h₂⟩⟩ := by
  simp only [BasedPageLoops.atPin, sl2_trace_eq_of_isConj (pin.ρ i) hconj]

/-- Every page word `w : D.Words` is conjugate to an `ExternalPinWord B` with the same pinned
squared trace. -/
theorem BasedPageLoops.exists_externalPinWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) :
    ∃ (e : ExternalPinWord B) (h : e.1 = w.1),
      IsConj (D.read w.1 w.2.val) (h ▸ e.2.val) ∧
      D.atPin w = (pin.ρ e.1 e.2.val).val.trace ^ 2 := by
  rcases w with ⟨i, ⟨p, hp⟩⟩
  rcases hp with rfl | ⟨g, hg, hconj⟩
  · refine ⟨⟨2, ⟨D.read 2 p, Or.inl ⟨0, B.handle_surjective (D.read 2 p)⟩⟩⟩, rfl,
      IsConj.refl _, rfl⟩
  · exact ⟨⟨i, ⟨g, hg⟩⟩, rfl, hconj,
      congrArg (· ^ 2) (sl2_trace_eq_of_isConj (pin.ρ i) hconj)⟩

/-- Every `ExternalPinWord B` is realized (up to inversion of the external circle) by an
`ExternalWord B`, with identical squared trace under every `SL₂` representation. -/
theorem ExternalPinWord.exists_externalWord (B : BarGroups) (e : ExternalPinWord B) :
    ∃ u : ExternalWord B e.1,
      (e.2.val = u.eval ∨ e.2.val = u.eval⁻¹) ∧
      ∀ (K : Type) [Field K] (ρ : B.H e.1 →* SL₂ K),
        (ρ e.2.val).val.trace ^ 2 = (ρ u.eval).val.trace ^ 2 := by
  rcases e with ⟨i, ⟨g, hg⟩⟩
  rcases hg with ⟨j, x, rfl⟩ | rfl | rfl
  · exact ⟨.piece j x, Or.inl rfl, fun _ _ _ => rfl⟩
  · exact ⟨.circle, Or.inl rfl, fun _ _ _ => rfl⟩
  · refine ⟨.circle, Or.inr rfl, fun K _ ρ => ?_⟩
    simp only [ExternalWord.eval, map_inv, sl2_trace_inv]

/-- Every page word `w : D.Words` is conjugate to an `ExternalWord B w.1` (or its inverse) with the
exact same pinned squared trace `D.atPin w`. -/
theorem BasedPageLoops.exists_externalWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) :
    ∃ u : ExternalWord B w.1,
      (IsConj (D.read w.1 w.2.val) u.eval ∨ IsConj (D.read w.1 w.2.val) u.eval⁻¹) ∧
      D.atPin w = (pin.ρ w.1 u.eval).val.trace ^ 2 := by
  rcases w with ⟨i, ⟨p, hp⟩⟩
  rcases hp with rfl | ⟨g, hg, hconj⟩
  · obtain ⟨a, ha⟩ := B.handle_surjective (D.read 2 p)
    refine ⟨.piece 0 a, Or.inl ?_, ?_⟩
    · change IsConj (D.read 2 p) (B.incl 2 0 a)
      rw [ha]
    · simp only [BasedPageLoops.atPin, ExternalWord.eval, ha]
  · obtain ⟨u, hu_eq, hu_tr⟩ := ExternalPinWord.exists_externalWord B ⟨i, ⟨g, hg⟩⟩
    refine ⟨u, ?_, ?_⟩
    · rcases hu_eq with hu | hu
      · exact Or.inl (by simpa only [← hu] using hconj)
      · exact Or.inr (by simpa only [← hu] using hconj)
    · exact (congrArg (· ^ 2) (sl2_trace_eq_of_isConj (pin.ρ i) hconj)).trans
        (hu_tr k (pin.ρ i))

/-- Choose an `ExternalWord B w.1` representing the conjugacy class of a page word `w : D.Words`. -/
noncomputable def BasedPageLoops.toExternalWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) : ExternalWord B w.1 :=
  Classical.choose (D.exists_externalWord w)

/-- `D.read w.1 w.2.val` is conjugate to `(D.toExternalWord w).eval` or its inverse. -/
theorem BasedPageLoops.isConj_toExternalWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) :
    IsConj (D.read w.1 w.2.val) (D.toExternalWord w).eval ∨
      IsConj (D.read w.1 w.2.val) (D.toExternalWord w).eval⁻¹ :=
  (Classical.choose_spec (D.exists_externalWord w)).1

/-- The pinned squared trace `D.atPin w` equals the squared trace of `D.toExternalWord w`. -/
theorem BasedPageLoops.atPin_eq_toExternalWord {B : BarGroups} {pin : MatchedPin k B}
    (D : BasedPageLoops pin) (w : D.Words) :
    D.atPin w = (pin.ρ w.1 (D.toExternalWord w).eval).val.trace ^ 2 :=
  (Classical.choose_spec (D.exists_externalWord w)).2

end PageLoopsExternal

/-! ### 6. Pole exclusion for realizable pins and `DetectionPin` assembly on `DetectionManifold` -/

namespace Characters

open SL2 KnotBar.Satellite SweepAlgebra MatchedPoint MatchedCoordinateRing
open scoped PowerSeries LaurentSeries

/-- Finite-word pole exclusion given an affine-rigid, realizable `MatchedPinData` on finitely
generated constituent and handlebody groups (`rigid`, `hreal`, `hfg`, `handle`) over a Noetherian
ring `R` (paper X, lines 2130–2219). -/
theorem exists_finite_pole_test_of_realizable {B : BarGroups} {k : Type} [Field k] [CharZero k]
    (pin : MatchedPinData k B) (rigid : pin.AffineRigid) (hreal : pin.Realizable)
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (hfg : ∀ i : Fin 2, ∀ j, Group.FG (B.piece i.castSucc j))
    (handle : Group.FG (B.H 2)) :
    ∃ s : Finset (Σ i, ExternalWord B i),
      Algebra.adjoin R
        (Set.range fun j : s => squareSymbol (universal B R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K) (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra B R →+* K⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal B R) R j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap k L (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ z : ExternalAlgebra B R, φ z ∈ (integralSeries O).range) := by
  obtain ⟨s, hs⟩ := exists_finite_external_generators B R hfg handle
  refine ⟨s, hs, fun K L _ _ _ _ _ O base incl d A φ hC hX hres htop => ?_⟩
  exact ⟨external_low_coeff_zero pin rigid hreal (fun j : s => j.val) hs O base incl d A φ
      hC hX hres htop,
    external_integral_series pin rigid hreal (fun j : s => j.val) hs O base incl d A φ
      hC hX hres htop⟩

/-- Finite-word pole exclusion transported along any
`BarGroups.MarkedEquiv B (satelliteBarGroups ...)` and any field homomorphism `f : K →+* L`. -/
theorem exists_finite_pole_test_transport {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {B : BarGroups} (e : BarGroups.MarkedEquiv B (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hrigid : pin.AffineRigid) (f : K →+* L)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    let pinB : MatchedPinData L B := (pin.baseChange f).transport e
    ∃ s : Finset (Σ i, ExternalWord B i),
      Algebra.adjoin R
        (Set.range fun j : s => squareSymbol (universal B R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L' : Type) [Field K'] [IsAlgClosed K'] [Field L'] [IsAlgClosed L'] [Algebra L L']
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L')
        (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra B R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal B R) R j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap L L' (tr (pinB.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ z : ExternalAlgebra B R, φ z ∈ (integralSeries O).range) := by
  have hfg : ∀ i : Fin 2, ∀ j, Group.FG (B.piece i.castSucc j) := fun i j => by
    have := satelliteBarGroups_piece_fg p₁ p₂ hp₁ hp₂ i j
    exact e.symm.piece_fg i.castSucc j
  have hhandle : Group.FG (B.H 2) := by
    have := satelliteBarGroups_handle_fg p₁ p₂ hp₁ hp₂
    exact e.symm.group_fg 2
  exact exists_finite_pole_test_of_realizable ((pin.baseChange f).transport e)
    ((hrigid.baseChange f).transport e)
    (((satellitePin_realizable pin).baseChange f).transport e) R hfg hhandle

end Characters

section DetectionPinAssembly

variable {k : Type} [Field k] [CharZero k]

/-- Narrow Heegaard marking data directly on the placed bar `(m.sphere.placedBar i).marked` of a
`DetectionManifold m`. Converting via `toNarrowMarking` satisfies `pin_bar` definitionally. -/
structure PlacedBarNarrowMarking (m : DetectionManifold) (i : Fin 3)
    (ρ : m.sphere.bars.H i →* SL₂ k) where
  /-- The genus of the Heegaard surface. -/
  genus : ℕ
  two_le_genus : 2 ≤ genus
  /-- The images of `x₀ = 1, x₁, …, x_g` in `π₁ H`. -/
  word : Fin (genus + 1) → m.sphere.bars.H i
  word_zero : word 0 = 1
  generates : Subgroup.closure (Set.range word) = ⊤
  /-- The two vertices of each edge of the triangulation. -/
  edge : Fin (3 * genus - 3) → Fin (genus + 1) × Fin (genus + 1)
  /-- The three edges of each triangle. -/
  pants : Fin (2 * genus - 2) → Fin 3 → Fin (3 * genus - 3)
  triangle : ∀ P, ∃ a b c : Fin (genus + 1), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a, b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b, c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a, c)
  two_faces : ∀ e, (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2
  /-- A relative splitting of the placed bar factor and both complete disk systems. -/
  splitting : KnotBar.BarHeegaardSplitting (m.sphere.placedBar i).marked.space genus
  /-- Embedded cuffs and complementary pants on that splitting surface. -/
  embeddedPants : KnotBar.BarPantsDecomposition splitting.surface pants
  /-- The cuff words match the based, oriented embedded cuffs. -/
  cuffClass_eq : ∀ e, (m.sphere.placedBar i).marked.groupEquiv (embeddedPants.cuffClass e) =
    word (edge e).1 * (word (edge e).2)⁻¹
  narrow : ∀ e, ∃ (j : Fin 3) (g : m.sphere.bars.H i),
    g * (word (edge e).1 * (word (edge e).2)⁻¹) * g⁻¹ ∈ (m.sphere.bars.incl i j).range
  independent : ∀ (P : Fin (2 * genus - 2)) (r : Fin 3 → AlgebraicClosure k),
    (∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ = algebraMap k (AlgebraicClosure k)
      ((ρ (word (edge (pants P t)).1 * (word (edge (pants P t)).2)⁻¹)).val.trace ^ 2 - 2)) →
    ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ t, r t ^ e t)

/-- Convert placed-bar narrow marking data to a `NarrowMarking` whose `bar` field is definitionally
`(m.sphere.placedBar i).marked`. -/
def PlacedBarNarrowMarking.toNarrowMarking {m : DetectionManifold} {i : Fin 3}
    {ρ : m.sphere.bars.H i →* SL₂ k} (M : PlacedBarNarrowMarking m i ρ) :
    NarrowMarking m.sphere.bars i ρ where
  genus := M.genus
  two_le_genus := M.two_le_genus
  word := M.word
  word_zero := M.word_zero
  generates := M.generates
  edge := M.edge
  pants := M.pants
  triangle := M.triangle
  two_faces := M.two_faces
  bar := (m.sphere.placedBar i).marked
  splitting := M.splitting
  embeddedPants := M.embeddedPants
  cuffClass_eq := M.cuffClass_eq
  narrow := M.narrow
  independent := M.independent

/-- Assemble a `DetectionPin` on a `DetectionManifold m` from an affine-rigid satellite
`MatchedPinData`, narrow markings on the placed bars of `m.sphere`, and page basepoints/tails. -/
def DetectionPin.ofSatellitePinData (m : DetectionManifold)
    (pinData : MatchedPinData k
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.AffineRigid)
    (marking : ∀ i, NarrowMarking m.sphere.bars i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (hbar : ∀ i, (marking i).bar = (m.sphere.placedBar i).marked)
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (marking i).bar.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    DetectionPin (k := k) m where
  pin :=
    { toMatchedPinData := pinData.transport m.groups.bars.symm
      affineRigid := hrigid.transport m.groups.bars.symm
      marking := marking }
  pin_bar := hbar
  loops := { base := base, tail := tail }

/-- Assemble a `DetectionPin` on `m` with `pin_bar` satisfied definitionally (`rfl`), using
`PlacedBarNarrowMarking` directly on `(m.sphere.placedBar i).marked`. -/
def DetectionPin.ofSatellitePinDataPlaced (m : DetectionManifold)
    (pinData : MatchedPinData k
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.AffineRigid)
    (marking : ∀ i, PlacedBarNarrowMarking m i
      ((pinData.transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    DetectionPin (k := k) m where
  pin :=
    { toMatchedPinData := pinData.transport m.groups.bars.symm
      affineRigid := hrigid.transport m.groups.bars.symm
      marking := fun i => (marking i).toNarrowMarking }
  pin_bar _ := rfl
  loops := { base := base, tail := tail }

/-- Assemble a `DetectionPin (k := k) m` with `pin_bar` satisfied definitionally from a satellite
`MatchedPinData K` over any field `K` equipped with a field embedding `f : K →+* k` (for example,
embedding a two-prime pin field into `ℂ`). -/
def DetectionPin.ofSatellitePinDataBaseChange {K : Type} [Field K] [CharZero K]
    (m : DetectionManifold) (f : K →+* k)
    (pinData : MatchedPinData K
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hrigid : pinData.AffineRigid)
    (marking : ∀ i, PlacedBarNarrowMarking m i
      (((pinData.baseChange f).transport m.groups.bars.symm).ρ i))
    (base : ∀ i, (marking i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((marking i).splitting.surface.incl (base i))) :
    DetectionPin (k := k) m :=
  DetectionPin.ofSatellitePinDataPlaced m (pinData.baseChange f) (hrigid.baseChange f)
    marking base tail

/-- Assemble a `DetectionPin` on `m` by transporting a full satellite `MatchedPin` and its
`BasedPageLoops` along `m.groups.bars.symm`. -/
noncomputable def DetectionPin.ofSatelliteMatchedPin (m : DetectionManifold)
    (pinSat : MatchedPin k
      (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂))
    (hbar : ∀ i, (pinSat.marking i).bar =
      (m.sphere.placedBar i).marked.transport m.groups.bars.symm)
    (loops : BasedPageLoops pinSat) :
    DetectionPin (k := k) m where
  pin := pinSat.transport m.groups.bars.symm
  pin_bar i := by
    change ((pinSat.marking i).bar).transport m.groups.bars.symm.symm =
      (m.sphere.placedBar i).marked
    rw [hbar i]
    exact MarkedBarSpace.transport_symm_transport m.groups.bars (m.sphere.placedBar i).marked
  loops := loops.transport m.groups.bars.symm

/-- Every constituent group of the two knot bars of a `DetectionManifold` is finitely generated,
via `m.groups.bars`. -/
theorem DetectionManifold.piece_fg (m : DetectionManifold) (i : Fin 2) (j : Fin 3) :
    Group.FG (m.sphere.bars.piece i.castSucc j) := by
  have := Characters.satelliteBarGroups_piece_fg m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂ i j
  exact m.groups.bars.piece_fg i.castSucc j

/-- The handlebody group of bar `45` on a `DetectionManifold` is finitely generated, via
`m.groups.bars`. -/
theorem DetectionManifold.handle_fg (m : DetectionManifold) :
    Group.FG (m.sphere.bars.H 2) := by
  have := Characters.satelliteBarGroups_handle_fg m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂
  exact m.groups.bars.group_fg 2

/-- Every `MatchedPinData` on the bars of a `DetectionManifold m` is realizable
(paper X, lines 2130–2138), by transporting `satellitePin_realizable` across `m.groups.bars`. -/
theorem DetectionManifold.pin_realizable (m : DetectionManifold)
    (pin : MatchedPinData k m.sphere.bars) : pin.Realizable := by
  have hsat : (pin.transport m.groups.bars).Realizable :=
    Characters.satellitePin_realizable (pin.transport m.groups.bars)
  simpa only [MatchedPinData.transport_symm_transport] using hsat.transport m.groups.bars.symm

/-- Given `D : DetectionPin (k := k) m`, its underlying `MatchedPinData` is realizable. -/
theorem DetectionPin.realizable {m : DetectionManifold} (D : DetectionPin (k := k) m) :
    D.pin.toMatchedPinData.Realizable :=
  m.pin_realizable D.pin.toMatchedPinData

open Characters.SL2 Characters.MatchedPoint Characters.MatchedCoordinateRing
open scoped PowerSeries LaurentSeries

/-- Finite-word pole exclusion given `D : DetectionPin (k := k) m` over any Noetherian ring `R`
(paper X, lines 2166–2219). -/
theorem DetectionPin.exists_finite_pole_test {m : DetectionManifold} (D : DetectionPin (k := k) m)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    ∃ s : Finset (Σ i, ExternalWord m.sphere.bars i),
      Algebra.adjoin R
        (Set.range fun j : s =>
          squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra m.sphere.bars R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap k L (tr (D.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ z : ExternalAlgebra m.sphere.bars R, φ z ∈ (integralSeries O).range) :=
  Characters.exists_finite_pole_test_of_realizable D.pin.toMatchedPinData D.pin.affineRigid
    D.realizable R m.piece_fg m.handle_fg

/-- **Pole exclusion for any finite collection of `BasedPageLoops.Words`, given
`D : DetectionPin (k := k) m`** (paper X, lines 1998–2024, 2166–2219).

Given any finite set `W : Finset D.loops.Words` and any Noetherian ring `R`, there is a finite
generating set `s` of external words of `m.sphere.bars` containing the external-word representative
`⟨w.1, D.loops.toExternalWord w⟩` of every `w ∈ W` (whose pin squared trace is `D.loops.atPin w`)
such that whenever a Laurent-series point `φ : ExternalAlgebra m.sphere.bars R →+* K'⸨X⸩` has
integral numerators `A j` over `X^d` reducing to zero below degree `d` and to the pin values in
degree `d` (matching `D.loops.atPin w` on every `w ∈ W`), all coefficients of degree `< d` vanish
and `φ z` is an integral power series for every `z : ExternalAlgebra m.sphere.bars R`. -/
theorem DetectionPin.basedPageLoops_finite_pole_exclusion {m : DetectionManifold}
    (D : DetectionPin (k := k) m) (R : Type) [CommRing R] [IsNoetherianRing R]
    (W : Finset D.loops.Words) :
    ∃ s : Finset (Σ i, ExternalWord m.sphere.bars i),
      (∀ w ∈ W, (⟨w.1, D.loops.toExternalWord w⟩ : Σ i, ExternalWord m.sphere.bars i) ∈ s) ∧
      Algebra.adjoin R
        (Set.range fun j : s =>
          squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra k L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra m.sphere.bars R →+* K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
        (∀ j : s, φ (squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) =
          integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap k L (tr (D.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ w : D.loops.Words,
          φ (squareSymbol (universal m.sphere.bars R) R w.1 (D.loops.toExternalWord w)) ∈
            (integralSeries O).range) ∧
        (∀ z : ExternalAlgebra m.sphere.bars R, φ z ∈ (integralSeries O).range) := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_finite_external_generators m.sphere.bars R m.piece_fg m.handle_fg
  let s : Finset (Σ i, ExternalWord m.sphere.bars i) :=
    s₀ ∪ W.image (fun w => ⟨w.1, D.loops.toExternalWord w⟩)
  have hsub : s₀ ⊆ s := Finset.subset_union_left
  have hs : Algebra.adjoin R
      (Set.range fun j : s =>
        squareSymbol (universal m.sphere.bars R) R j.val.1 j.val.2) = ⊤ := by
    rw [eq_top_iff, ← hs₀]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.val, hsub j.property⟩, rfl⟩
  refine ⟨s, fun w hw => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw), hs, ?_⟩
  intro K' L _ _ _ _ _ O base incl d A φ hC hX hres htop
  have hlow := external_low_coeff_zero D.pin.toMatchedPinData D.pin.affineRigid D.realizable
    (fun j : s => j.val) hs O base incl d A φ hC hX hres htop
  have hint := external_integral_series D.pin.toMatchedPinData D.pin.affineRigid D.realizable
    (fun j : s => j.val) hs O base incl d A φ hC hX hres htop
  exact ⟨hlow, fun w => hint _, hint⟩

end DetectionPinAssembly

/-! ### 7. Arbitrarily large two-prime rigid pins for `BarGroups.MarkedEquiv`-marked spheres -/

namespace Characters

open SL2 KnotBar.Satellite SweepAlgebra MatchedPoint MatchedCoordinateRing
open scoped PowerSeries LaurentSeries

/-- **Arbitrarily large two-prime rigid matched pin ready for transport along any
`BarGroups.MarkedEquiv` and any field extension** (paper X, lines 1103–1116, Proposition 3.2(1)–(3),
lines 1153–1313, 2130–2219; `PLAN.md` I.19, I.21–I.22).

For every `N : ℕ` and every nonzero `P ∈ (AlgebraicClosure ℚ)[c, C, h, H']`, there exist distinct
odd primes `N ≤ p₁ < p₂` (`5 ≤ p₁`), an algebraically closed characteristic-zero field `K` over
`AlgebraicClosure ℚ`, and a matched pin `pin₀ : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)`
avoiding `P` such that for EVERY `B : BarGroups`, EVERY marked equivalence
`e : BarGroups.MarkedEquiv B (satelliteBarGroups p₁ p₂ hp₁ hp₂)`, and EVERY field homomorphism
`f : K →+* L` into a characteristic-zero field `L`, the transported base-changed pin
`pin := (pin₀.baseChange f).transport e : MatchedPinData L B` simultaneously satisfies:
- rigidity on open subsets of `P¹` (`pin.Rigid`) and on the affine line (`pin.AffineRigid`);
- the generic-point realization property (`pin.Realizable`);
- whole-bar Zariski density on all three bars of `B` over `L`;
- nonzero tangent differentials for all four polygon traces `(x, y, X, Y)` over `L`;
- finite-word pole exclusion and `ExternalAlgebra` integrality over every Noetherian ring `R`. -/
theorem exists_two_prime_rigid_matchedPin_transport (N : ℕ)
    (P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (_ : Algebra (AlgebraicClosure ℚ) K)
      (pin₀ : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      MvPolynomial.aeval ![pin₀.c, pin₀.C, pin₀.h, pin₀.H'] P ≠ 0 ∧
      ∀ (B : BarGroups) (e : BarGroups.MarkedEquiv B (satelliteBarGroups p₁ p₂ hp₁ hp₂))
        (L : Type) [Field L] [CharZero L] (f : K →+* L),
        let pin : MatchedPinData L B := (pin₀.baseChange f).transport e
        pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
        (∀ (i : Fin 3) (Q : MvPolynomial (Fin 2 × Fin 2) L),
          (∀ g, MvPolynomial.eval (fun ij => (pin.ρ i g).val ij.1 ij.2) Q = 0) →
          ∀ A : SL₂ L, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) Q = 0) ∧
        (∀ v : Fin 4, ∃ ξ : Fin 5 → L,
          (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
          ξ v.castSucc ≠ 0) ∧
        (∀ (R : Type) [CommRing R] [IsNoetherianRing R],
          ∃ s : Finset (Σ i, ExternalWord B i),
            Algebra.adjoin R
              (Set.range fun j : s =>
                squareSymbol (universal B R) R j.val.1 j.val.2) = ⊤ ∧
            ∀ (K' L' : Type) [Field K'] [IsAlgClosed K'] [Field L'] [IsAlgClosed L'] [Algebra L L']
              (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L')
              (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra B R →+* K'⸨X⸩),
              (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
              (∀ j : s, φ (squareSymbol (universal B R) R j.val.1 j.val.2) =
                integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
              (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
              (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
                algebraMap L L' (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
              (∀ j n, n < d → (A j).coeff n = 0) ∧
              (∀ z : ExternalAlgebra B R, φ z ∈ (integralSeries O).range)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, _, pin₀, hp₁_p, hp₂_p, hN, hp₁5, hp12,
    hrigid, haff, hreal, hP_pin, -, -, -⟩ := exists_two_prime_rigid_matchedPin N P hP
  refine ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, inferInstance, pin₀,
    hp₁_p, hp₂_p, hN, hp₁5, hp12, hP_pin, fun B e L _ _ f => ?_⟩
  let pin : MatchedPinData L B := (pin₀.baseChange f).transport e
  exact ⟨(hrigid.baseChange f).transport e,
    (haff.baseChange f).transport e,
    (hreal.baseChange f).transport e,
    fun i Q hQ => pin.dense i Q hQ,
    pin.exists_tangent,
    fun R _ _ => exists_finite_pole_test_transport e pin₀ haff f R⟩

/-- Direct specialization to any `KnotBarSphere p₁ p₂` equipped with a `SphereGroupMarking`:
every rigid two-prime pin from `exists_two_prime_rigid_matchedPin` transports via `G.bars.symm`
and any field embedding `f : K →+* L` (e.g. `K →+* ℂ`) onto `S.bars`, preserving rigidity,
affine rigidity, realizability, whole-bar density, tangent differentials, and pole exclusion. -/
theorem exists_two_prime_rigid_matchedPin_for_sphere_marking (N : ℕ)
    (P : MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) (hP : P ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (_ : Algebra (AlgebraicClosure ℚ) K)
      (pin₀ : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      MvPolynomial.aeval ![pin₀.c, pin₀.C, pin₀.h, pin₀.H'] P ≠ 0 ∧
      ∀ (S : KnotBarSphere p₁ p₂) (G : SphereGroupMarking S)
        (L : Type) [Field L] [CharZero L] (f : K →+* L),
        let pin : MatchedPinData L S.bars := (pin₀.baseChange f).transport G.bars.symm
        pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
        (∀ (i : Fin 3) (Q : MvPolynomial (Fin 2 × Fin 2) L),
          (∀ g, MvPolynomial.eval (fun ij => (pin.ρ i g).val ij.1 ij.2) Q = 0) →
          ∀ A : SL₂ L, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) Q = 0) ∧
        (∀ v : Fin 4, ∃ ξ : Fin 5 → L,
          (matchingJacobian pin.c pin.h pin.C pin.H' pin.x pin.y pin.X pin.Y pin.Z).mulVec ξ = 0 ∧
          ξ v.castSucc ≠ 0) ∧
        (∀ (R : Type) [CommRing R] [IsNoetherianRing R],
          ∃ s : Finset (Σ i, ExternalWord S.bars i),
            Algebra.adjoin R
              (Set.range fun j : s =>
                squareSymbol (universal S.bars R) R j.val.1 j.val.2) = ⊤ ∧
            ∀ (K' L' : Type) [Field K'] [IsAlgClosed K'] [Field L'] [IsAlgClosed L'] [Algebra L L']
              (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L')
              (d : ℕ) (A : s → O⟦X⟧) (φ : ExternalAlgebra S.bars R →+* K'⸨X⸩),
              (∀ a, φ (algebraMap R _ a) = integralSeries O (PowerSeries.C (base a))) →
              (∀ j : s, φ (squareSymbol (universal S.bars R) R j.val.1 j.val.2) =
                integralSeries O (A j) / integralSeries O (PowerSeries.X ^ d)) →
              (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
              (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
                algebraMap L L' (tr (pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
              (∀ j n, n < d → (A j).coeff n = 0) ∧
              (∀ z : ExternalAlgebra S.bars R, φ z ∈ (integralSeries O).range)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, _, pin₀, hp₁_p, hp₂_p, hN, hp₁5, hp12, hP_pin, htrans⟩ :=
    exists_two_prime_rigid_matchedPin_transport N P hP
  exact ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, inferInstance, pin₀,
    hp₁_p, hp₂_p, hN, hp₁5, hp12, hP_pin,
    fun S G L _ _ f => htrans S.bars G.bars.symm L f⟩

end Characters

end ExoticS4
