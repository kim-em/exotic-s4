module

public import ExoticS4.Paper.MarkedDotCoefficient
public import ExoticS4.Paper.SignedCocenterSaddles
public import ExoticS4.Lib.Annular.MatchingFoamCut
public import ExoticS4.Lib.Gl2.BrundanStroppel.DiagonalProduct

/-!
# DG matching functors on generators and the top-dot criterion

Constructing a dg matching functor `F : matchingDisk hT r → J` into a target
dg category `J` reduces to specifying the single-sheet dots and undotted
matching arrows satisfying the `Arc₀` relations (`MatchingGenerators.toDGFunctor`).

When `J = T.disk m` for a `Gl2DiskTheory k` and `F.obj = T.web`, the known
graded ranks of `End(T.web a)` reduce diagonal quasi-isomorphism `(F.map a a).QuasiIso`
in all bidegrees to a single nonvanishing check per matching: that the top dot
product `∏_p dot a p` has nonzero cohomology class in `H^{0, 2m}`
(`MatchingGenerators.diagonal_quasiIso_of_topDot`).

This wires directly into `SignedPowerExcision.bound_of_matching_functor` and
`Annular.adjoint_iso_of_matching_functors` (X 4454–4467, 4721–4745).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Annular

open CategoryTheory Equiv

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)

section ArcDotSlide

variable {O : Type} [Fintype O]

/-- In `Arc₀`, composing with a single-sheet dot on the left agrees with
composing with the same sheet dot on the right (F 1196–1200). -/
theorem Arc₀.dot₀_comp_eq_comp_dot₀ (a b : Arc pig k O)
    (f : (Arc₀.reduce pig k O).obj a ⟶ (Arc₀.reduce pig k O).obj b) (p : O) :
    Arc₀.dot₀ a p ≫ f = f ≫ Arc₀.dot₀ b p := by
  obtain ⟨g, rfl⟩ := Arc₀.map_surjective f
  change (Arc₀.reduce pig k O).map (Arc.dotEnd a p) ≫ (Arc₀.reduce pig k O).map g =
    (Arc₀.reduce pig k O).map g ≫ (Arc₀.reduce pig k O).map (Arc.dotEnd b p)
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (Arc₀.reduce pig k O).map
  apply Subtype.ext
  rw [Arc.comp_dotEnd_val]
  change (pig.lam 1 * pig.dot p) * g.val * pig.theta = pig.dot p * g.val
  calc (pig.lam 1 * pig.dot p) * g.val * pig.theta
      = (pig.lam 1 * pig.theta) * (pig.dot p * g.val) := by ring
    _ = 1 * (pig.dot p * g.val) := by rw [pig.lam_one_mul_theta]
    _ = pig.dot p * g.val := one_mul _

/-- The single-sheet dot `dot₀ a p` equals the singleton dotted basis element
on the circle of `p`. -/
theorem Arc₀.dot₀_eq_dotted₀ (a : Arc pig k O) (p : O) :
    Arc₀.dot₀ a p = Arc₀.dotted₀ hT a a {Quotient.mk _ p} := by
  classical
  simpa only [dotted_empty_id hT a, Category.id_comp, Finset.notMem_empty, ite_false,
    Finset.insert_empty] using Arc₀.dotted₀_comp_dot₀ hT a a ∅ p

end ArcDotSlide

section Generators

variable {m : ℕ} (r : Matching m) (J : DGCat k)

local notation "A" => Matching.toArc pig k r

open Classical in
/-- Generator presentation of a dg matching functor `matchingDisk hT r → J`:
closed single-sheet dots in `(0, 2)` and closed undotted matching arrows in
`(0, m - c(a, b))` satisfying the reduced `Arc₀` relations (X 3982–3996, 4454–4464). -/
structure MatchingGenerators where
  /-- Image of each noncrossing matching web in `J`. -/
  obj : Matching m → J.Obj
  /-- Single-sheet dot endomorphism on `obj a` at even foot `p`. -/
  dot : ∀ a : Matching m, Matching.Evens m → (J.Hom (obj a) (obj a)).V
  dot_deg : ∀ a p, dot a p ∈ (J.Hom (obj a) (obj a)).deg 0 2
  dot_closed : ∀ a p, (J.Hom (obj a) (obj a)).d (dot a p) = 0
  dot_comm : ∀ a p q, J.compL _ _ _ (dot a p) (dot a q) = J.compL _ _ _ (dot a q) (dot a p)
  dot_sq : ∀ a p, J.compL _ _ _ (dot a p) (dot a p) = 0
  /-- Undotted generator arrow from `obj a` to `obj b`. -/
  undot : ∀ a b : Matching m, (J.Hom (obj a) (obj b)).V
  undot_deg : ∀ a b, undot a b ∈ (J.Hom (obj a) (obj b)).deg 0 (Arc₀.degree (A a) (A b) ∅)
  undot_closed : ∀ a b, (J.Hom (obj a) (obj b)).d (undot a b) = 0
  undot_self : ∀ a, undot a a = J.id (obj a)
  /-- Single-sheet dots slide across every undotted generator. -/
  dot_slide : ∀ a b p,
    J.compL _ _ _ (dot b p) (undot a b) = J.compL _ _ _ (undot a b) (dot a p)
  /-- Two feet in the same circle of `a ∪ b̄` act by the same dot on `undot a b`. -/
  dot_sameCycle : ∀ a b {p q},
    ((A b).perm⁻¹ * (A a).perm).SameCycle p q →
      J.compL _ _ _ (dot b p) (undot a b) = J.compL _ _ _ (dot b q) (undot a b)
  /-- Composition of two undotted generators matches the `Arc₀` basis expansion,
  evaluated by applying the circle dots in each term. -/
  undot_comp : ∀ a b c,
    haveI : LeftCommutative (fun (C : Quotient (Perm.SameCycle.setoid ((A c).perm⁻¹ * (A a).perm)))
        (w : (J.Hom (obj a) (obj c)).V) => J.compL _ _ _ (dot c C.out) w) :=
      ⟨fun C₁ C₂ w => by rw [← J.compL_assoc, dot_comm c C₁.out C₂.out, J.compL_assoc]⟩
    J.compL _ _ _ (undot b c) (undot a b) =
      ∑ S : Finset (Quotient (Perm.SameCycle.setoid ((A c).perm⁻¹ * (A a).perm))),
        (Arc₀.dotted₀Basis hT (A a) (A c)).repr
          (Arc₀.dotted₀ hT (A a) (A b) ∅ ≫ Arc₀.dotted₀ hT (A b) (A c) ∅) S •
        (S.val.foldr (fun C w => J.compL _ _ _ (dot c C.out) w) (undot a c))

namespace MatchingGenerators

variable {hT r J} (M : MatchingGenerators hT r J)

/-- Left composition with circle representatives commutes on any target Hom space. -/
local instance circleDot_leftComm (a b : Matching m) :
    LeftCommutative (fun (C : Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm)))
        (w : (J.Hom (M.obj a) (M.obj b)).V) =>
      J.compL _ _ _ (M.dot b C.out) w) :=
  ⟨fun C₁ C₂ w => by
    rw [← J.compL_assoc, M.dot_comm b C₁.out C₂.out, J.compL_assoc]⟩

/-- Apply the dots of a finite set of circles `S` of `a ∪ b̄` to a chain in `Hom(a, b)`. -/
def applyDots {a b : Matching m}
    (S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm))))
    (v : (J.Hom (M.obj a) (M.obj b)).V) : (J.Hom (M.obj a) (M.obj b)).V :=
  S.val.foldr (fun C w => J.compL _ _ _ (M.dot b C.out) w) v

theorem applyDots_empty {a b : Matching m} (v : (J.Hom (M.obj a) (M.obj b)).V) :
    M.applyDots (a := a) (b := b) ∅ v = v := rfl

open Classical in
theorem applyDots_insert {a b : Matching m}
    {C : Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm))}
    {S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm)))}
    (hC : C ∉ S) (v : (J.Hom (M.obj a) (M.obj b)).V) :
    M.applyDots (insert C S) v = J.compL _ _ _ (M.dot b C.out) (M.applyDots S v) := by
  simp only [applyDots, Finset.insert_val_of_notMem hC, Multiset.foldr_cons]

theorem applyDots_comp_dot_comm {a b : Matching m}
    (S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm))))
    (p : Matching.Evens m) (v : (J.Hom (M.obj a) (M.obj b)).V) :
    J.compL _ _ _ (M.dot b p) (M.applyDots S v) =
      M.applyDots S (J.compL _ _ _ (M.dot b p) v) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert C S hC ih =>
    rw [M.applyDots_insert hC, M.applyDots_insert hC, ← ih,
      ← J.compL_assoc, M.dot_comm b p C.out, J.compL_assoc]

/-- Image of the dotted basis element `dotted₀ a b S` in `J`. -/
def basisImage (a b : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm)))) :
    (J.Hom (M.obj a) (M.obj b)).V :=
  M.applyDots S (M.undot a b)

theorem basisImage_empty (a b : Matching m) :
    M.basisImage a b ∅ = M.undot a b := rfl

theorem basisImage_deg (a b : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm)))) :
    M.basisImage a b S ∈ (J.Hom (M.obj a) (M.obj b)).deg 0 (Arc₀.degree (A a) (A b) S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact M.undot_deg a b
  | insert C S hC ih =>
    rw [basisImage, M.applyDots_insert hC]
    have hdeg : Arc₀.degree (A a) (A b) (insert C S) = 2 + Arc₀.degree (A a) (A b) S := by
      simp only [Arc₀.degree, Finset.card_insert_of_notMem hC, Nat.cast_add, Nat.cast_one]
      omega
    rw [hdeg]
    exact J.compL_mem _ _ _ (M.dot_deg b C.out) ih (zero_add 0) rfl

theorem basisImage_closed (a b : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm)))) :
    (J.Hom (M.obj a) (M.obj b)).d (M.basisImage a b S) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact M.undot_closed a b
  | insert C S hC ih =>
    rw [basisImage, M.applyDots_insert hC, J.d_compL, M.dot_closed b C.out]
    change J.compL _ _ _ 0 _ +
      J.compL _ _ _ _ ((J.Hom (M.obj a) (M.obj b)).d (M.basisImage a b S)) = 0
    rw [ih, map_zero, LinearMap.zero_apply, map_zero, add_zero]

open Classical in
theorem comp_dot_basisImage (a b : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm))))
    (p : Matching.Evens m) :
    J.compL _ _ _ (M.dot b p) (M.basisImage a b S) =
      if Quotient.mk _ p ∈ S then 0 else M.basisImage a b (insert (Quotient.mk _ p) S) := by
  classical
  let C : Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm)) := Quotient.mk _ p
  have hcyc : ((A b).perm⁻¹ * (A a).perm).SameCycle p C.out :=
    (Quotient.exact (Quotient.out_eq C)).symm
  have hrep : J.compL _ _ _ (M.dot b p) (M.undot a b) =
      J.compL _ _ _ (M.dot b C.out) (M.undot a b) := M.dot_sameCycle a b hcyc
  by_cases hmem : C ∈ S
  · rw [ite_eq_left hmem]
    have hS : insert C (S.erase C) = S := Finset.insert_erase hmem
    rw [← hS, basisImage, M.applyDots_insert (Finset.notMem_erase C S),
      M.applyDots_comp_dot_comm, M.applyDots_comp_dot_comm,
      ← J.compL_assoc, M.dot_comm b p C.out, J.compL_assoc, hrep,
      ← J.compL_assoc, M.dot_sq b C.out, map_zero, LinearMap.zero_apply]
    clear hS hmem hrep hcyc
    induction (S.erase C) using Finset.induction_on with
    | empty => rfl
    | insert D T hD ih => rw [M.applyDots_insert hD, ih, map_zero]
  · rw [ite_eq_right hmem, basisImage, basisImage, M.applyDots_insert hmem,
      M.applyDots_comp_dot_comm, hrep, ← M.applyDots_comp_dot_comm]

/-- The chain map on Hom complexes induced by `MatchingGenerators`. -/
def mapHom (a b : Matching m) :
    GComplex.Hom ((matchingDisk hT r).Hom a b) (J.Hom (M.obj a) (M.obj b)) where
  f := (Arc₀.dotted₀Basis hT (A a) (A b)).constr k (M.basisImage a b)
  comm := by
    refine (Arc₀.dotted₀Basis hT (A a) (A b)).ext fun S => ?_
    change ((Arc₀.dotted₀Basis hT (A a) (A b)).constr k (M.basisImage a b)) 0 =
      (J.Hom (M.obj a) (M.obj b)).d
        (((Arc₀.dotted₀Basis hT (A a) (A b)).constr k (M.basisImage a b))
          (Arc₀.dotted₀Basis hT (A a) (A b) S))
    rw [map_zero, Module.Basis.constr_basis, M.basisImage_closed a b S]
  deg_le h q := by
    by_cases hh : h = 0
    · subst hh
      change Arc₀.homDeg hT (A a) (A b) q ≤ _
      rw [Arc₀.homDeg, Submodule.span_le]
      rintro _ ⟨⟨S, hS⟩, rfl⟩
      change ((Arc₀.dotted₀Basis hT (A a) (A b)).constr k (M.basisImage a b))
          (Arc₀.dotted₀ hT (A a) (A b) S) ∈ (J.Hom (M.obj a) (M.obj b)).deg 0 q
      rw [show Arc₀.dotted₀ hT (A a) (A b) S = Arc₀.dotted₀Basis hT (A a) (A b) S by
          simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply],
        Module.Basis.constr_basis, ← hS]
      exact M.basisImage_deg a b S
    · change (if h = 0 then Arc₀.homDeg hT (A a) (A b) q else ⊥) ≤ _
      simp [hh]

@[simp] theorem mapHom_dotted₀ (a b : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm)))) :
    (M.mapHom a b).f (Arc₀.dotted₀ hT (A a) (A b) S) = M.basisImage a b S := by
  have h : Arc₀.dotted₀ hT (A a) (A b) S = Arc₀.dotted₀Basis hT (A a) (A b) S := by
    simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
  rw [h]
  exact Module.Basis.constr_basis (Arc₀.dotted₀Basis hT (A a) (A b)) k (M.basisImage a b) S

theorem mapHom_comp_dot₀ (a b : Matching m)
    (x : ((matchingDisk hT r).Hom a b).V) (p : Matching.Evens m) :
    (M.mapHom a b).f (x ≫ Arc₀.dot₀ (A b) p) = J.compL _ _ _ (M.dot b p) ((M.mapHom a b).f x) := by
  let lhs : ((matchingDisk hT r).Hom a b).V →ₗ[k] (J.Hom (M.obj a) (M.obj b)).V :=
    (M.mapHom a b).f ∘ₗ (Linear.comp ((Arc₀.reduce pig k _).obj (A a))
      ((Arc₀.reduce pig k _).obj (A b)) ((Arc₀.reduce pig k _).obj (A b))).flip
        (Arc₀.dot₀ (A b) p)
  let rhs : ((matchingDisk hT r).Hom a b).V →ₗ[k] (J.Hom (M.obj a) (M.obj b)).V :=
    J.compL _ _ _ (M.dot b p) ∘ₗ (M.mapHom a b).f
  have heq : lhs = rhs := (Arc₀.dotted₀Basis hT (A a) (A b)).ext fun S => by
    simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
    change (M.mapHom a b).f (Arc₀.dotted₀ hT (A a) (A b) S ≫ Arc₀.dot₀ (A b) p) =
      J.compL _ _ _ (M.dot b p) ((M.mapHom a b).f (Arc₀.dotted₀ hT (A a) (A b) S))
    rw [Arc₀.dotted₀_comp_dot₀, M.mapHom_dotted₀, M.comp_dot_basisImage]
    split_ifs <;> simp
  exact LinearMap.congr_fun heq x

theorem mapHom_comp_basis (a b c : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm))))
    (S' : Finset (Quotient (Perm.SameCycle.setoid ((A c).perm⁻¹ * (A b).perm)))) :
    (M.mapHom a c).f (Arc₀.dotted₀ hT (A a) (A b) S ≫ Arc₀.dotted₀ hT (A b) (A c) S') =
      J.compL _ _ _ (M.basisImage b c S') (M.basisImage a b S) := by
  classical
  induction S' using Finset.induction_on with
  | insert C' S' hC' ih' =>
    have hdot' : Arc₀.dotted₀ hT (A b) (A c) (insert C' S') =
        Arc₀.dotted₀ hT (A b) (A c) S' ≫ Arc₀.dot₀ (A c) C'.out := by
      rw [Arc₀.dotted₀_comp_dot₀, Quotient.out_eq, ite_eq_right hC']
    rw [hdot', ← Category.assoc, M.mapHom_comp_dot₀, ih']
    conv_rhs => rw [basisImage, M.applyDots_insert hC']
    rw [← J.compL_assoc]
    rfl
  | empty =>
    rw [basisImage_empty]
    induction S using Finset.induction_on with
    | empty =>
      rw [basisImage_empty, M.undot_comp a b c]
      let v := Arc₀.dotted₀ hT (A a) (A b) ∅ ≫ Arc₀.dotted₀ hT (A b) (A c) ∅
      have hexp := (Arc₀.dotted₀Basis hT (A a) (A c)).sum_repr v
      change (M.mapHom a c).f v = _
      conv_lhs => rw [← hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [map_smul]
      simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply, M.mapHom_dotted₀]
      rfl
    | insert C S hC ih =>
      have hdot : Arc₀.dotted₀ hT (A a) (A b) (insert C S) =
          Arc₀.dotted₀ hT (A a) (A b) S ≫ Arc₀.dot₀ (A b) C.out := by
        rw [Arc₀.dotted₀_comp_dot₀, Quotient.out_eq, ite_eq_right hC]
      rw [hdot, Category.assoc, Arc₀.dot₀_comp_eq_comp_dot₀, ← Category.assoc,
        M.mapHom_comp_dot₀, ih]
      conv_rhs => rw [basisImage, M.applyDots_insert hC]
      rw [← J.compL_assoc, M.dot_slide b c C.out, J.compL_assoc]
      rfl

/-- Assemble the full `DGCat.DGFunctor (matchingDisk hT r) J` from the
generator presentation (X 3982–3996, 4454–4464). -/
def toDGFunctor : DGCat.DGFunctor (matchingDisk hT r) J where
  obj := M.obj
  map := M.mapHom
  map_id a := by
    change (M.mapHom a a).f (𝟙 ((Arc₀.reduce pig k _).obj (A a))) = J.id (M.obj a)
    rw [← dotted_empty_id hT (A a), M.mapHom_dotted₀, basisImage_empty, M.undot_self]
  map_comp a b c f g := by
    let lhs : ((matchingDisk hT r).Hom b c).V →ₗ[k]
        ((matchingDisk hT r).Hom a b).V →ₗ[k] (J.Hom (M.obj a) (M.obj c)).V :=
      ((Linear.comp ((Arc₀.reduce pig k _).obj (A a)) ((Arc₀.reduce pig k _).obj (A b))
        ((Arc₀.reduce pig k _).obj (A c))).flip).compr₂ (M.mapHom a c).f
    let rhs : ((matchingDisk hT r).Hom b c).V →ₗ[k]
        ((matchingDisk hT r).Hom a b).V →ₗ[k] (J.Hom (M.obj a) (M.obj c)).V :=
      (J.compL (M.obj a) (M.obj b) (M.obj c)).compl₁₂ (M.mapHom b c).f (M.mapHom a b).f
    have heq : lhs = rhs :=
      (Arc₀.dotted₀Basis hT (A b) (A c)).ext fun S' =>
        (Arc₀.dotted₀Basis hT (A a) (A b)).ext fun S => by
          simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
          change (M.mapHom a c).f
              (Arc₀.dotted₀ hT (A a) (A b) S ≫ Arc₀.dotted₀ hT (A b) (A c) S') =
            J.compL _ _ _ ((M.mapHom b c).f (Arc₀.dotted₀ hT (A b) (A c) S'))
              ((M.mapHom a b).f (Arc₀.dotted₀ hT (A a) (A b) S))
          rw [M.mapHom_dotted₀, M.mapHom_dotted₀]
          exact M.mapHom_comp_basis a b c S S'
    exact LinearMap.congr_fun (LinearMap.congr_fun heq g) f

open Classical in
/-- The top-dotted diagonal generator on `a`, applying one dot to every arc of `a`. -/
def topDot (a : Matching m) : (J.Hom (M.obj a) (M.obj a)).V :=
  M.basisImage a a Finset.univ

open Classical in
theorem topDot_closed (a : Matching m) : (J.Hom (M.obj a) (M.obj a)).d (M.topDot a) = 0 :=
  M.basisImage_closed a a Finset.univ

/-- **Top-dot criterion for diagonal injectivity**: if the top dot product on `a`
has nonzero cohomology class in `End(M.obj a)`, then `(M.toDGFunctor.map a a).mapH`
is injective on total cohomology (X 4454–4464). -/
theorem mapH_diag_injective_of_topDot (a : Matching m)
    (htop : (J.Hom (M.obj a) (M.obj a)).cls (M.topDot a) (M.topDot_closed a) ≠ 0) :
    Function.Injective (M.toDGFunctor.map a a).mapH := by
  classical
  let φ := M.toDGFunctor.map a a
  let C := (matchingDisk hT r).Hom a a
  let E := J.Hom (M.obj a) (M.obj a)
  let B := Arc₀.dotted₀Basis hT (A a) (A a)
  have hli : LinearIndependent k
      (fun S => E.cls (M.basisImage a a S) (M.basisImage_closed a a S)) := by
    rw [linearIndependent_iff']
    intro t c hsum
    by_contra hne
    push Not at hne
    let s := t.filter (fun S => c S ≠ 0)
    have hs : s.Nonempty := by
      obtain ⟨S, hSt, hcS⟩ := hne
      exact ⟨S, Finset.mem_filter.mpr ⟨hSt, hcS⟩⟩
    obtain ⟨S₀, hS₀s, hmin⟩ := s.exists_min_image Finset.card hs
    have hcS₀ : c S₀ ≠ 0 := (Finset.mem_filter.mp hS₀s).2
    let comp := J.cohomologyCategory.compL (M.obj a) (M.obj a) (M.obj a)
      (E.cls (M.basisImage a a S₀ᶜ) (M.basisImage_closed a a S₀ᶜ))
    have hmul := congrArg comp hsum
    rw [map_zero, map_sum] at hmul
    have hterm (S : Finset _) (hSt : S ∈ t) :
        comp (c S • E.cls (M.basisImage a a S) (M.basisImage_closed a a S)) =
          if S = S₀ then c S₀ • E.cls (M.topDot a) (M.topDot_closed a) else 0 := by
      rw [map_smul]
      by_cases hcS : c S = 0
      · have hne₀ : S ≠ S₀ := fun he => hcS₀ (he ▸ hcS)
        rw [ite_eq_right hne₀, hcS, zero_smul]
      · have hprod : comp (E.cls (M.basisImage a a S) (M.basisImage_closed a a S)) =
            φ.mapH (C.cls (Arc₀.dotted₀ hT (A a) (A a) S ≫
              Arc₀.dotted₀ hT (A a) (A a) S₀ᶜ) rfl) := by
          have hlhs : comp (E.cls (M.basisImage a a S) (M.basisImage_closed a a S)) =
              E.cls (J.compL _ _ _ (M.basisImage a a S₀ᶜ) (M.basisImage a a S))
                ((J.comp _ _ _).map_closed
                  (GComplex.tensor_closed (M.basisImage_closed a a S₀ᶜ)
                    (M.basisImage_closed a a S))) :=
            (J.comp (M.obj a) (M.obj a) (M.obj a)).cohomologyTensor_cls
              (M.basisImage_closed a a S₀ᶜ) (M.basisImage_closed a a S)
          have hrhs : φ.mapH (C.cls (Arc₀.dotted₀ hT (A a) (A a) S ≫
                Arc₀.dotted₀ hT (A a) (A a) S₀ᶜ) rfl) =
              E.cls ((M.mapHom a a).f (Arc₀.dotted₀ hT (A a) (A a) S ≫
                Arc₀.dotted₀ hT (A a) (A a) S₀ᶜ)) (φ.map_closed rfl) :=
            GComplex.Hom.mapH_cls φ _ rfl
          rw [hlhs, hrhs]
          exact E.cls_congr _ _ (M.mapHom_comp_basis a a a S S₀ᶜ).symm
        rw [hprod, Arc₀.dotted₀_end_comp]
        by_cases hEq : S = S₀
        · subst hEq
          simp only [↓reduceIte, disjoint_compl_right, Finset.union_compl]
          have hcls : φ.mapH (C.cls (Arc₀.dotted₀ hT (A a) (A a) Finset.univ) rfl) =
              E.cls ((M.mapHom a a).f (Arc₀.dotted₀ hT (A a) (A a) Finset.univ))
                (φ.map_closed rfl) :=
            GComplex.Hom.mapH_cls φ _ rfl
          rw [hcls]
          exact congrArg (c S • ·) (E.cls_congr _ _ (M.mapHom_dotted₀ a a Finset.univ))
        · rw [ite_eq_right hEq]
          have hcard : S₀.card ≤ S.card := hmin S (Finset.mem_filter.mpr ⟨hSt, hcS⟩)
          have hndisj : ¬ Disjoint S S₀ᶜ := by
            intro hd
            have hsub : S ⊆ S₀ := fun x hx => by
              by_contra hnx
              exact Finset.disjoint_left.mp hd hx (Finset.mem_compl.mpr hnx)
            exact hEq (Finset.eq_of_subset_of_card_le hsub hcard)
          rw [ite_eq_right hndisj]
          change c S • φ.mapH 0 = 0
          rw [map_zero, smul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' t S₀,
      ite_eq_left (Finset.mem_filter.mp hS₀s).1] at hmul
    exact hcS₀ ((smul_eq_zero.mp hmul).resolve_right htop)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  have hCd : C.d = 0 := rfl
  obtain ⟨v, rfl⟩ := (C.clsMap_bijective hCd).2 ξ
  have hexp := B.sum_repr v
  have hcls : C.clsMap hCd v = ∑ S : Finset _, B.repr v S • C.cls (B S) rfl := by
    conv_lhs => rw [← hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => by rw [map_smul]; rfl
  rw [hcls, map_sum] at hξ
  have hmap : ∑ S : Finset _, φ.mapH (B.repr v S • C.cls (B S) rfl) =
      ∑ S : Finset _,
        B.repr v S • E.cls (M.basisImage a a S) (M.basisImage_closed a a S) :=
    Finset.sum_congr rfl fun S _ => by
      rw [map_smul]
      have hm : φ.mapH (C.cls (B S) rfl) = E.cls (φ.f (B S)) (φ.map_closed rfl) :=
        GComplex.Hom.mapH_cls φ (B S) rfl
      rw [hm]
      have hBS : B S = Arc₀.dotted₀ hT (A a) (A a) S := by
        simp only [B, Arc₀.dotted₀Basis, Module.Basis.mk_apply]
      exact congrArg (B.repr v S • ·)
        (E.cls_congr _ _ ((congrArg φ.f hBS).trans (M.mapHom_dotted₀ a a S)))
  rw [hmap] at hξ
  have hzero := (linearIndependent_iff'.mp hli) Finset.univ (fun S => B.repr v S) hξ
  rw [hcls]
  exact Finset.sum_eq_zero fun S hS => by rw [hzero S hS, zero_smul]

/-- **Top-dot criterion for diagonal quasi-isomorphism** into any `Gl2DiskTheory k`:
checking `cls (topDot a) ≠ 0` suffices for `(M.toDGFunctor.map a a).QuasiIso` in
all bidegrees (X 4454–4464). -/
theorem diagonal_quasiIso_of_topDot {T : Gl2DiskTheory k}
    (M : MatchingGenerators hT r (T.disk m)) (webs : M.obj = T.web) (a : Matching m)
    (htop : ((T.disk m).Hom (M.obj a) (M.obj a)).cls (M.topDot a) (M.topDot_closed a) ≠ 0) :
    (M.toDGFunctor.map a a).QuasiIso := by
  let φ := M.toDGFunctor.map a a
  have hinj : Function.Injective φ.mapH := M.mapH_diag_injective_of_topDot a htop
  refine ⟨hinj, fun y => ?_⟩
  let E := (T.disk m).Hom (M.obj a) (M.obj a)
  obtain ⟨S, hs⟩ := E.exists_sum_HProj y
  change y = ∑ p ∈ S, E.HProj p y at hs
  rw [hs]
  suffices ∀ p : ℤ × ℤ, ∃ x, φ.mapH x = E.HProj p y by
    choose g hg using this
    exact ⟨∑ p ∈ S, g p, by rw [map_sum]; exact Finset.sum_congr rfl fun p _ => hg p⟩
  rintro ⟨h, q⟩
  have hmem : E.HProj (h, q) y ∈ E.Hdeg h q := E.HProj_mem (h, q) y
  by_cases hh : h = 0
  · subst hh
    let f : ((matchingDisk hT r).Hom a a).Hdeg 0 q →ₗ[k] E.Hdeg 0 q :=
      (φ.mapH.comp (((matchingDisk hT r).Hom a a).Hdeg 0 q).subtype).codRestrict (E.Hdeg 0 q)
        fun x => by
          obtain ⟨u, du, hu, hx⟩ := ((matchingDisk hT r).Hom a a).exists_cls_of_mem_Hdeg x.property
          change φ.mapH x.val ∈ E.Hdeg 0 q
          rw [← hx, GComplex.Hom.mapH_cls]
          exact E.cls_mem_Hdeg _ (φ.deg_le 0 q hu)
    have hfinj : Function.Injective f := fun x₁ x₂ hEq =>
      Subtype.ext (hinj (congrArg Subtype.val hEq))
    have : Module.Finite k (((matchingDisk hT r).Hom a a).Hdeg 0 q) :=
      Module.Finite.equiv (Arc₀.homDegEquivHdeg hT (A a) (A a) q)
    have : Module.Finite k (E.Hdeg 0 q) :=
      show Module.Finite k (((T.disk m).Hom (M.obj a) (M.obj a)).Hdeg 0 q) from
        (congrFun webs a).symm ▸ T.hom_finite m a a q
    have hrank : Module.finrank k (((matchingDisk hT r).Hom a a).Hdeg 0 q) =
        Module.finrank k (E.Hdeg 0 q) := by
      have hl := (Arc₀.homDegEquivHdeg hT (A a) (A a) q).finrank_eq.symm.trans
        (Matching.finrank_homDeg_toArc a a pig k hT r q)
      have hr : Module.finrank k (E.Hdeg 0 q) = arcRank m (a.circleCount a) q :=
        show Module.finrank k (((T.disk m).Hom (M.obj a) (M.obj a)).Hdeg 0 q) = _ from
          (congrFun webs a).symm ▸ T.hom_rank m a a q
      exact hl.trans hr.symm
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hfinj
      ⟨E.HProj (0, q) y, hmem⟩
    exact ⟨x.val, congrArg Subtype.val hx⟩
  · have hbot : E.Hdeg h q = ⊥ :=
      show ((T.disk m).Hom (M.obj a) (M.obj a)).Hdeg h q = ⊥ from
        (congrFun webs a).symm ▸ T.hom_h m a a h q hh
    rw [hbot, Submodule.mem_bot] at hmem
    exact ⟨0, (map_zero _).trans hmem.symm⟩

/-- Any dg matching functor `matchingDisk hT r → J` induces a `MatchingGenerators`
presentation, so generator data adds no extra obligation beyond `DGFunctor`. -/
def ofDGFunctor (F : DGCat.DGFunctor (matchingDisk hT r) J) : MatchingGenerators hT r J where
  obj := F.obj
  dot a p := (F.map a a).f (Arc₀.dot₀ (A a) p)
  dot_deg a p := by
    have hd : Arc₀.dot₀ (A a) p ∈ ((matchingDisk hT r).Hom a a).deg 0 2 := by
      rw [Arc₀.dot₀_eq_dotted₀ hT]
      change Arc₀.dotted₀ hT (A a) (A a) {Quotient.mk _ p} ∈ Arc₀.homDeg hT (A a) (A a) 2
      exact Submodule.subset_span ⟨⟨{Quotient.mk _ p}, by simp [Arc₀.degree, Arc₀.circles_self]⟩,
        rfl⟩
    exact (F.map a a).deg_le 0 2 hd
  dot_closed a p := (F.map a a).map_closed rfl
  dot_comm a p q := by
    have h1 := F.map_comp a a a (Arc₀.dot₀ (A a) q) (Arc₀.dot₀ (A a) p)
    have h2 := F.map_comp a a a (Arc₀.dot₀ (A a) p) (Arc₀.dot₀ (A a) q)
    exact h1.symm.trans
      ((congrArg (F.map a a).f
        (Arc₀.dot₀_comp_eq_comp_dot₀ (A a) (A a) (Arc₀.dot₀ (A a) p) q)).trans h2)
  dot_sq a p := by
    have h1 := F.map_comp a a a (Arc₀.dot₀ (A a) p) (Arc₀.dot₀ (A a) p)
    have hz : Arc₀.dot₀ (A a) p ≫ Arc₀.dot₀ (A a) p = 0 := by
      rw [Arc₀.dot₀_eq_dotted₀ hT, Arc₀.dotted₀_end_comp]
      simp
    exact h1.symm.trans ((congrArg (F.map a a).f hz).trans (map_zero _))
  undot a b := (F.map a b).f (Arc₀.dotted₀ hT (A a) (A b) ∅)
  undot_deg a b := (F.map a b).deg_le 0 _
    (show Arc₀.dotted₀ hT (A a) (A b) ∅ ∈ ((matchingDisk hT r).Hom a b).deg 0
        (Arc₀.degree (A a) (A b) ∅) from
      Submodule.subset_span ⟨⟨∅, rfl⟩, rfl⟩)
  undot_closed a b := (F.map a b).map_closed rfl
  undot_self a := by rw [dotted_empty_id hT]; exact F.map_id a
  dot_slide a b p := by
    have h1 := F.map_comp a b b (Arc₀.dotted₀ hT (A a) (A b) ∅) (Arc₀.dot₀ (A b) p)
    have h2 := F.map_comp a a b (Arc₀.dot₀ (A a) p) (Arc₀.dotted₀ hT (A a) (A b) ∅)
    exact h1.symm.trans
      ((congrArg (F.map a b).f
        (Arc₀.dot₀_comp_eq_comp_dot₀ (A a) (A b) (Arc₀.dotted₀ hT (A a) (A b) ∅) p).symm).trans h2)
  dot_sameCycle a b {p q} hcyc := by
    have h1 := F.map_comp a b b (Arc₀.dotted₀ hT (A a) (A b) ∅) (Arc₀.dot₀ (A b) p)
    have h2 := F.map_comp a b b (Arc₀.dotted₀ hT (A a) (A b) ∅) (Arc₀.dot₀ (A b) q)
    have hcomp : Arc₀.dotted₀ hT (A a) (A b) ∅ ≫ Arc₀.dot₀ (A b) p =
        Arc₀.dotted₀ hT (A a) (A b) ∅ ≫ Arc₀.dot₀ (A b) q := by
      rw [Arc₀.dotted₀_comp_dot₀, Arc₀.dotted₀_comp_dot₀]
      simp only [Finset.notMem_empty, ↓reduceIte]
      have hq : (Quotient.mk (Perm.SameCycle.setoid ((A b).perm⁻¹ * (A a).perm)) p) =
          Quotient.mk _ q := Quotient.sound hcyc
      rw [hq]
    exact h1.symm.trans ((congrArg (F.map a b).f hcomp).trans h2)
  undot_comp a b c := by
    classical
    have h1 := F.map_comp a b c (Arc₀.dotted₀ hT (A a) (A b) ∅) (Arc₀.dotted₀ hT (A b) (A c) ∅)
    refine h1.symm.trans ?_
    let v := Arc₀.dotted₀ hT (A a) (A b) ∅ ≫ Arc₀.dotted₀ hT (A b) (A c) ∅
    have hexp := (Arc₀.dotted₀Basis hT (A a) (A c)).sum_repr v
    change (F.map a c).f v = _
    conv_lhs => rw [← hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul]
    congr 1
    simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
    induction S using Finset.induction_on with
    | empty => rfl
    | insert C S hC ih =>
      have hdot : Arc₀.dotted₀ hT (A a) (A c) (insert C S) =
          Arc₀.dotted₀ hT (A a) (A c) S ≫ Arc₀.dot₀ (A c) C.out := by
        rw [Arc₀.dotted₀_comp_dot₀, Quotient.out_eq, ite_eq_right hC]
      have hc := F.map_comp a c c (Arc₀.dotted₀ hT (A a) (A c) S) (Arc₀.dot₀ (A c) C.out)
      rw [Finset.insert_val_of_notMem hC, Multiset.foldr_cons]
      exact (congrArg (F.map a c).f hdot).trans
        (hc.trans (congrArg (J.compL _ _ _ ((F.map c c).f (Arc₀.dot₀ (A c) C.out)))
          (ih (Finset.mem_univ _))))

/-- Concrete non-vacuity instance: the reduced foam matching category
`foamMatchingDisk pig r` carries `MatchingGenerators` at every arity `m`. -/
def ofFoam : MatchingGenerators hT r (foamMatchingDisk (k := k) pig r) :=
  ofDGFunctor (Tangle.MatchingModel.fromArcDGOn pig hT (Matching.toArc pig k r))

/-- At arity `0`, `MatchingGenerators` into any `Gl2DiskTheory k` is constructed
unconditionally and has nonzero top dot (X 4342–4343). -/
def ofZeroDisk (T : Gl2DiskTheory k) (r₀ : Matching 0) :
    MatchingGenerators hT r₀ (T.disk 0) where
  obj := T.web
  dot _ p := Fin.elim0 p.val
  dot_deg _ p := Fin.elim0 p.val
  dot_closed _ p := Fin.elim0 p.val
  dot_comm _ p := Fin.elim0 p.val
  dot_sq _ p := Fin.elim0 p.val
  undot a b := by
    have hab : a = b := by
      cases a; cases b; congr; ext i; exact Fin.elim0 i
    subst hab
    exact (T.disk 0).id (T.web a)
  undot_deg a b := by
    have hab : a = b := by
      cases a; cases b; congr; ext i; exact Fin.elim0 i
    subst hab
    simpa [Arc₀.degree, Arc₀.circles_self] using (T.disk 0).id_deg (T.web a)
  undot_closed a b := by
    have hab : a = b := by
      cases a; cases b; congr; ext i; exact Fin.elim0 i
    subst hab
    exact (T.disk 0).id_closed (T.web a)
  undot_self _ := rfl
  dot_slide _ _ p := Fin.elim0 p.val
  dot_sameCycle _ _ {p} := Fin.elim0 p.val
  undot_comp a b c := by
    classical
    have hab : a = b := by cases a; cases b; congr; ext i; exact Fin.elim0 i
    have hbc : b = c := by cases b; cases c; congr; ext i; exact Fin.elim0 i
    subst hab; subst hbc
    have huniq : ∀ S : Finset (Quotient (Perm.SameCycle.setoid
        ((Matching.toArc pig k r₀ a).perm⁻¹ * (Matching.toArc pig k r₀ a).perm))), S = ∅ := by
      intro S
      ext C
      simp only [Finset.notMem_empty, iff_false]
      intro _
      exact Fin.elim0 C.out.val
    rw [Finset.sum_eq_single ∅]
    · have h1 : (Arc₀.dotted₀Basis hT (Matching.toArc pig k r₀ a)
          (Matching.toArc pig k r₀ a)).repr
          (Arc₀.dotted₀ hT (Matching.toArc pig k r₀ a) (Matching.toArc pig k r₀ a) ∅ ≫
            Arc₀.dotted₀ hT (Matching.toArc pig k r₀ a) (Matching.toArc pig k r₀ a) ∅) ∅ = 1 := by
        rw [dotted_empty_id hT, Category.id_comp, ← dotted_empty_id hT]
        have h0 : Arc₀.dotted₀ hT (Matching.toArc pig k r₀ a)
            (Matching.toArc pig k r₀ a) ∅ =
            Arc₀.dotted₀Basis hT (Matching.toArc pig k r₀ a)
              (Matching.toArc pig k r₀ a) ∅ := by
          simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
        rw [h0, Module.Basis.repr_self, Finsupp.single_eq_same]
      rw [h1, one_smul]
      exact (T.disk 0).id_comp (T.web a) (T.web a) ((T.disk 0).id (T.web a))
    · intro S _ hS; exact (hS (huniq S)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- At arity `1`, a single closed square-zero dot `x` in bidegree `(0, 2)` on
`T.web Matching.oneArc` determines `MatchingGenerators hT Matching.oneArc (T.disk 1)`
(X 4731–4734). -/
def ofOneArcDot (T : Gl2DiskTheory k)
    (x : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).V)
    (hxDeg : x ∈ ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).deg 0 2)
    (hxClosed : ((T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)).d x = 0)
    (hxSq : (T.disk 1).compL _ _ _ x x = 0) :
    MatchingGenerators hT Matching.oneArc (T.disk 1) where
  obj := T.web
  dot a _ := by rw [MarkedMeridionalCut.eq_oneArc a]; exact x
  dot_deg a _ := by cases MarkedMeridionalCut.eq_oneArc a; exact hxDeg
  dot_closed a _ := by cases MarkedMeridionalCut.eq_oneArc a; exact hxClosed
  dot_comm a _ _ := by cases MarkedMeridionalCut.eq_oneArc a; rfl
  dot_sq a _ := by cases MarkedMeridionalCut.eq_oneArc a; exact hxSq
  undot a b := by
    cases MarkedMeridionalCut.eq_oneArc a
    cases MarkedMeridionalCut.eq_oneArc b
    exact (T.disk 1).id (T.web Matching.oneArc)
  undot_deg a b := by
    cases MarkedMeridionalCut.eq_oneArc a
    cases MarkedMeridionalCut.eq_oneArc b
    simpa [Arc₀.degree, Arc₀.circles_self] using (T.disk 1).id_deg (T.web Matching.oneArc)
  undot_closed a b := by
    cases MarkedMeridionalCut.eq_oneArc a
    cases MarkedMeridionalCut.eq_oneArc b
    exact (T.disk 1).id_closed (T.web Matching.oneArc)
  undot_self a := by cases MarkedMeridionalCut.eq_oneArc a; rfl
  dot_slide a b _ := by
    cases MarkedMeridionalCut.eq_oneArc a
    cases MarkedMeridionalCut.eq_oneArc b
    rw [(T.disk 1).compL_id, (T.disk 1).id_compL]
  dot_sameCycle a b {_ _} _ := by
    cases MarkedMeridionalCut.eq_oneArc a
    cases MarkedMeridionalCut.eq_oneArc b
    rfl
  undot_comp a b c := by
    classical
    cases MarkedMeridionalCut.eq_oneArc a
    cases MarkedMeridionalCut.eq_oneArc b
    cases MarkedMeridionalCut.eq_oneArc c
    have hid : Arc₀.dotted₀ hT (Matching.toArc pig k Matching.oneArc Matching.oneArc)
          (Matching.toArc pig k Matching.oneArc Matching.oneArc) ∅ ≫
        Arc₀.dotted₀ hT (Matching.toArc pig k Matching.oneArc Matching.oneArc)
          (Matching.toArc pig k Matching.oneArc Matching.oneArc) ∅ =
        Arc₀.dotted₀Basis hT (Matching.toArc pig k Matching.oneArc Matching.oneArc)
          (Matching.toArc pig k Matching.oneArc Matching.oneArc) ∅ := by
      rw [dotted_empty_id hT, Category.id_comp, ← dotted_empty_id hT]
      simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
    rw [hid]
    rw [Finset.sum_eq_single ∅]
    · rw [Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
      exact (T.disk 1).id_comp (T.web Matching.oneArc) (T.web Matching.oneArc)
        ((T.disk 1).id (T.web Matching.oneArc))
    · intro S _ hS
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hS, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim

end MatchingGenerators

end Generators

end ExoticS4.Gl2.Annular

namespace ExoticS4.SignedPowerExcision

open CategoryTheory Gl2 Gl2.Annular

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : ExoticS4.Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut) {P Q : List Bool} (i : SignedCutIndex P Q)
  (r : Matching i.pairs)

include E

/-- All-arity degree-two multiplicity bound directly from generator data
(`MatchingGenerators`) and nonvanishing of the top dot product on each matching
(X 4454–4464). -/
theorem bound_of_matching_generators (M : MatchingGenerators hT r (T.disk i.pairs))
    (webs : M.obj = T.web)
    (topDot : ∀ a, ((T.disk i.pairs).Hom (M.obj a) (M.obj a)).cls
      (M.topDot a) (M.topDot_closed a) ≠ 0) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * i.pairs) 2 :=
  E.bound_of_matching_functor hT i r M.toDGFunctor webs
    (fun a => M.diagonal_quasiIso_of_topDot webs a (topDot a))

include hT in
/-- All-arity degree-two multiplicity bound from a dg functor out of the reduced
foam matching category `foamMatchingDisk pig r`, quasi-isomorphic on diagonal Homs
(X 4454–4464). -/
theorem bound_of_foam_functor
    (F : DGCat.DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk i.pairs))
    (webs : F.obj = T.web) (diagonal : ∀ a, (F.map a a).QuasiIso) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * i.pairs) 2 := by
  let G := (Tangle.MatchingModel.fromArcDGOn pig hT (Matching.toArc pig k r)).comp F
  refine E.bound_of_matching_functor hT i r G webs fun a => ?_
  have hfrom : ((Tangle.MatchingModel.fromArcDGOn pig hT
      (Matching.toArc pig k r)).map a a).QuasiIso := by
    have hbij : Function.Bijective ((Tangle.MatchingModel.fromArcDGOn pig hT
        (Matching.toArc pig k r)).map a a).f :=
      ⟨Function.LeftInverse.injective (Tangle.MatchingModel.toArcDGOn_fromArcDGOn pig hT _ a a),
        Function.RightInverse.surjective (Tangle.MatchingModel.fromArcDGOn_toArcDGOn pig hT _ a a)⟩
    exact GComplex.Hom.quasiIso_of_bijective _ hbij
  change Function.Bijective ((F.map a a).comp _).mapH
  rw [show ((F.map a a).comp _).mapH = (F.map a a).mapH ∘ₗ _ from
    LinearMap.ext (GComplex.Hom.mapH_comp _ _)]
  exact (diagonal a).comp hfrom

end ExoticS4.SignedPowerExcision

namespace ExoticS4.Annular

open CategoryTheory TauCeti Gl2 Gl2.Annular

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : GeometricLabelCut B.core B.pure irrep}

/-- Full constant-`PGL₂` adjoint exhaustion directly from generator data
`MatchingGenerators` and nonvanishing of the top dot on each matching
(X 4454–4467, 4721–4745). -/
theorem adjoint_iso_of_matching_generators (E : SignedPowerExcision op cut)
    {Adj N : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ N) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (M : ∀ e, MatchingGenerators hT (ref e) (T.disk (idx e).pairs))
    (webs : ∀ e, (M e).obj = T.web (m := (idx e).pairs))
    (topDot : ∀ e a, ((T.disk (idx e).pairs).Hom ((M e).obj a) ((M e).obj a)).cls
      ((M e).topDot a) ((M e).topDot_closed a) ≠ 0)
    (homIso : ∀ e, (power e ⟶ N) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, TauCeti.halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) :
    IsIso ι :=
  adjoint_iso_of_matching_functors hT E ι power separates feet idx arity ref
    (fun e => (M e).toDGFunctor) webs
    (fun e a => (M e).diagonal_quasiIso_of_topDot (webs e) a (topDot e a))
    homIso tensorRule

/-- Full constant-`PGL₂` adjoint exhaustion from dg functors out of the reduced
foam matching categories `foamMatchingDisk pig (ref e)` (X 4454–4467, 4721–4745). -/
theorem adjoint_iso_of_foam_functors (hT : Transcendental k pig.teeVal)
    (E : SignedPowerExcision op cut)
    {Adj N : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ N) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (F : ∀ e, DGCat.DGFunctor (foamMatchingDisk (k := k) pig (ref e)) (T.disk (idx e).pairs))
    (webs : ∀ e, (F e).obj = T.web (m := (idx e).pairs))
    (diagonal : ∀ e a, ((F e).map a a).QuasiIso)
    (homIso : ∀ e, (power e ⟶ N) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, TauCeti.halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) :
    IsIso ι := by
  apply isIso_of_power_multiplicity_bound ι power separates
  · intro e
    have := (E.bound_of_foam_functor hT (idx e) (ref e) (F e) (webs e) (diagonal e)).1
    exact Module.Finite.equiv (homIso e).symm
  · intro e
    have h := (E.bound_of_foam_functor hT (idx e) (ref e) (F e) (webs e) (diagonal e)).2
    rw [arity e] at h
    exact (homIso e).finrank_eq.le.trans (h.trans (tensorRule e))

end ExoticS4.Annular
