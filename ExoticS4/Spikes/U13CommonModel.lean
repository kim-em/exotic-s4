module

public import ExoticS4.Lib.Homological.DGCat.CommonDiagonal
public import ExoticS4.Lib.Homological.Filtration

/-! # An off-diagonal boundary obstructs strict naturality (X l.7997–8001)

The target has one forward Hom with generators `v,b,h`, with `d h = b`,
and no reverse Hom. Both paths become equal in the quotient by `b,h`.
-/

public section

namespace ExoticS4.Spikes.U13

open DGCat GComplex TensorProduct

variable {k : Type} [Field k]

set_option allowUnsafeReducibility true in
attribute [local reducible] GComplex.unit GComplex.ofModule

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

private def leftScalar (V : GComplex k) : Hom ((unit k).tensor V) V where
  f := TensorProduct.lift (LinearMap.lsmul k V.V)
  comm := TensorProduct.ext' fun r x => by
    change (TensorProduct.lift (LinearMap.lsmul k V.V)) (((unit k).tensor V).d (r ⊗ₜ x)) =
      V.d (r • x)
    rw [tensor_d_tmul]
    simp [unit, TensorProduct.lift.tmul, LinearMap.lsmul_apply]
  deg_le h q z hz := by
    refine tensorDeg_le (unit k) V (h := h) (q := q)
      (S := (V.deg h q).comap (TensorProduct.lift (LinearMap.lsmul k V.V))) ?_ hz
    intro i j r x hr hx
    change r • x ∈ V.deg h q
    by_cases hh : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hh
      exact (V.deg h q).smul_mem r (by simpa only [sub_zero] using hx)
    · have hzero : r = 0 := by simpa [unit, hh] using hr
      rw [hzero, zero_smul]
      exact zero_mem _

private def rightScalar (V : GComplex k) : Hom (V.tensor (unit k)) V where
  f := TensorProduct.lift (LinearMap.lsmul k V.V).flip
  comm := TensorProduct.ext' fun x r => by
    change (TensorProduct.lift (LinearMap.lsmul k V.V).flip) ((V.tensor (unit k)).d (x ⊗ₜ r)) =
      V.d (r • x)
    rw [tensor_d_tmul]
    simp [unit, TensorProduct.lift.tmul]
  deg_le h q z hz := by
    refine tensorDeg_le V (unit k) (h := h) (q := q)
      (S := (V.deg h q).comap (TensorProduct.lift (LinearMap.lsmul k V.V).flip)) ?_ hz
    intro i j x r hx hr
    change r • x ∈ V.deg h q
    by_cases hh : h - i = 0 ∧ q - j = 0
    · obtain rfl : h = i := sub_eq_zero.mp hh.1
      obtain rfl : q = j := sub_eq_zero.mp hh.2
      exact (V.deg _ _).smul_mem r hx
    · have hzero : r = 0 := by simpa [unit, hh] using hr
      rw [hzero, zero_smul]
      exact zero_mem _

private def zeroMap (V W : GComplex k) : Hom V W where
  f := 0
  comm := by simp
  deg_le _ _ _ _ := zero_mem _

private theorem leftScalar_apply (V : GComplex k) (r : k) (x : V.V) :
    (leftScalar V).f (r ⊗ₜ x) = r • x :=
  TensorProduct.lift.tmul _ _

private theorem rightScalar_apply (V : GComplex k) (x : V.V) (r : k) :
    (rightScalar V).f (x ⊗ₜ r) = r • x :=
  TensorProduct.lift.tmul _ _

private theorem zeroMap_apply (V W : GComplex k) (x : V.V) :
    (zeroMap V W).f x = 0 := rfl

private abbrev arrowHom (V : GComplex k) : Bool → Bool → GComplex k
  | false, true => V
  | true, false => ofModule (Fin 0 → k)
  | _, _ => unit k

private def arrowComposition (V : GComplex k) : ∀ a b c,
    Hom ((arrowHom V b c).tensor (arrowHom V a b)) (arrowHom V a c)
  | false, false, false => leftScalar (unit k)
  | true, true, true => leftScalar (unit k)
  | false, false, true => rightScalar V
  | false, true, true => leftScalar V
  | false, true, false | true, false, false | true, false, true | true, true, false =>
      zeroMap _ _

set_option linter.unusedTactic false in
private abbrev arrowCategory (V : GComplex k) : DGCat k where
  Obj := Bool
  Hom := arrowHom V
  comp := arrowComposition V
  id a := match a with | false => (1 : k) | true => (1 : k)
  id_deg a := by cases a <;> simp [arrowHom, unit]
  id_closed a := by cases a <;> rfl
  id_comp a b f := by
    cases a <;> cases b
    all_goals first
      | exact Subsingleton.elim _ _
      | (simp only [arrowComposition]; erw [leftScalar_apply]; exact one_smul _ _)
  comp_id a b f := by
    cases a <;> cases b
    all_goals first
      | exact Subsingleton.elim _ _
      | (simp only [arrowComposition]; erw [leftScalar_apply]; exact mul_one _)
      | (simp only [arrowComposition]; erw [rightScalar_apply]; exact one_smul _ _)
  assoc a b c e f g h := by
    cases a <;> cases b <;> cases c <;> cases e
    all_goals first
      | exact Subsingleton.elim _ _
      | (simp only [arrowComposition]
         repeat first | erw [leftScalar_apply] | erw [rightScalar_apply] | erw [zeroMap_apply]
         all_goals simp [smul_smul, smul_eq_mul, mul_comm, mul_left_comm])

private def liftMap {V W : GComplex k} (φ : Hom V W) : ∀ (a b : Bool),
    Hom ((arrowCategory V).Hom a b) ((arrowCategory W).Hom a b)
  | false, true => φ
  | false, false | true, false | true, true => Hom.id _

set_option linter.unusedTactic false in
private def lift {V W : GComplex k} (φ : Hom V W) :
    DGFunctor (arrowCategory V) (arrowCategory W) where
  obj a := a
  map := liftMap φ
  map_id a := by cases a <;> rfl
  map_comp a b c f g := by
    cases a <;> cases b <;> cases c
    all_goals
      simp only [liftMap, arrowCategory, arrowComposition, Hom.id, LinearMap.id_apply]
      repeat first | erw [leftScalar_apply] | erw [rightScalar_apply] | erw [zeroMap_apply]
      all_goals first | rfl | exact map_smul _ _ _

private def boundaryInclusion : Hom (unit k) (ofModule (k × k)) where
  f := LinearMap.inr k k k
  comm := LinearMap.ext fun _ => rfl
  deg_le h q x hx := by
    change x ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) at hx
    change (0, x) ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k (k × k))
    split_ifs at hx ⊢ with e
    · exact Submodule.mem_top
    · rw [(Submodule.mem_bot _).mp hx]
      exact zero_mem _

private abbrev forward := cone (boundaryInclusion (k := k))

private theorem forward_d (a b c : k) : (forward (k := k)).d (a, b, c) = (0, 0, a) := by
  refine (cone_d_apply boundaryInclusion a (b, c)).trans ?_
  simp [boundaryInclusion, unit, ofModule]

private def pathMap (s : k) : Hom (unit k) forward where
  f := LinearMap.mk
    ⟨fun x : k => (0, x, s * x), fun x y => by simp [mul_add]⟩
    (fun r x => by simp [mul_left_comm])
  comm := LinearMap.ext fun x => by
    change (0, (0 : k), (s * 0)) = (forward (k := k)).d (0, x, s * x)
    rw [forward_d, mul_zero]
  deg_le h q x hx := by
    change x ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) at hx
    refine ⟨(zero_mem ((unit k).deg (h + 1) q)), ?_⟩
    change (x, s * (x : k)) ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k (k × k))
    split_ifs at hx ⊢ with e
    · exact Submodule.mem_top
    · rw [(Submodule.mem_bot _).mp hx, mul_zero]
      exact (zero_mem (⊥ : Submodule k (k × k)))

private def collapseMap : Hom (forward (k := k)) (unit k) where
  f := LinearMap.fst k k k ∘ₗ LinearMap.snd k k (k × k)
  comm := LinearMap.ext fun ⟨a, b⟩ => by
    exact congrArg (fun p => p.2.1) (forward_d (k := k) a b.1 b.2)
  deg_le h q x hx := by
    have hx' := hx.2
    change x.2 ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k (k × k)) at hx'
    change x.2.1 ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k)
    split_ifs at hx' ⊢ with hn
    · exact Submodule.mem_top
    · exact congrArg Prod.fst ((Submodule.mem_bot _).mp hx')

private theorem collapseMap_quasiIso : (collapseMap (k := k)).QuasiIso := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro ξ hξ
    obtain ⟨⟨a, b, c⟩, h, rfl⟩ := exists_cls ξ
    have ha : a = 0 := by
      have hd := (forward_d (k := k) a b c).symm.trans h
      exact congrArg (fun p => p.2.2) hd
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
    obtain ⟨z, hz⟩ := hξ
    have hb : b = 0 := hz.symm
    exact (cls_eq_zero_iff_exists _ _ h).2 ⟨(c, 0, 0), by
      rw [forward_d, ha, hb]⟩
  · intro ξ
    obtain ⟨x, _, rfl⟩ := exists_cls ξ
    have hx : (forward (k := k)).d (0, x, 0) = 0 := forward_d 0 x 0
    exact ⟨GComplex.cls _ _ hx, (collapseMap (k := k)).mapH_cls _ hx⟩

/-- The two-object source of the fixed-model regression. -/
def source : DGCat k := arrowCategory (unit k)

/-- The target with one nonzero off-diagonal boundary. -/
def target : DGCat k := arrowCategory (forward (k := k))

/-- Read the forward generator as `v`. -/
def lowerPath : DGFunctor (source (k := k)) target :=
  lift (pathMap 0)

/-- Read the same forward generator as `v + d h`. -/
def upperPath : DGFunctor (source (k := k)) target :=
  lift (pathMap 1)

private def Q : DGFunctor (target (k := k)) source :=
  lift collapseMap

private theorem collapse_qff : (Q (k := k)).IsQuasiFullyFaithful := by
  change ∀ a b : Bool, (liftMap (collapseMap (k := k)) a b).QuasiIso
  intro a b
  cases a <;> cases b
  · exact (GComplex.Hom.id (unit k)).quasiIso_of_bijective Function.bijective_id
  · exact collapseMap_quasiIso
  · exact (GComplex.Hom.id (ofModule (k := k) (Fin 0 → k))).quasiIso_of_bijective
      Function.bijective_id
  · exact (GComplex.Hom.id (unit k)).quasiIso_of_bijective Function.bijective_id

/-- The two fixed-model paths cannot admit the strict natural transformation
required by the old page interface (X l.7997–8001). -/
theorem no_strict_naturality : IsEmpty (DGFunctor.NatQuasiIso (lowerPath (k := k)) upperPath) := by
  refine ⟨fun η => ?_⟩
  have hn := η.natural false true (1 : k)
  change (leftScalar forward).f ((η.η true : k) ⊗ₜ (0, 1, 0 * 1)) =
    (rightScalar forward).f ((0, 1, 1 * 1) ⊗ₜ (η.η false : k)) at hn
  rw [leftScalar_apply, rightScalar_apply] at hn
  have hzero : (η.η false : k) = 0 := by
    have h := congrArg (fun p : k × (k × k) => p.2.2) hn
    simpa using h.symm
  obtain ⟨z, hz⟩ := η.θ_η false
  change (leftScalar (unit k)).f ((η.θ false : k) ⊗ₜ (η.η false : k)) = (1 : k) + 0 at hz
  rw [leftScalar_apply, hzero, smul_zero, add_zero] at hz
  exact zero_ne_one hz

/-- The same paths have the required relative diagonal in the common quotient. -/
theorem has_common_sewing : Nonempty (DGFunctor.CommonSewing (lowerPath (k := k)) upperPath) :=
  ⟨DGFunctor.CommonSewing.ofPostcompEq Q collapse_qff (by
    unfold lowerPath upperPath Q DGFunctor.comp lift
    congr 1
    funext a b
    cases a <;> cases b <;> rfl)⟩

end ExoticS4.Spikes.U13
