/-
Arc-theory `SphericalFunctoriality`, concrete equatorial unknot `FramedLink`, and conditional
`ofArcBend` → `DiskBallEvaluator` → `DerivedGluingTheory` assembly given `ArcDiskGluingInputs`
(C3 / C1.movie / C5a; F Theorem 1.1, l.237–287, 1181–1302).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.ArcBend
public import ExoticS4.Lib.Gluing.KhovanovLasagnaAssembly
public import ExoticS4.Lib.Gluing.MultiInputSplitBall

/-!
# Arc-theory spherical functoriality, equatorial unknot, and `DerivedGluingTheory` assembly

This module connects the constructed arc disk theory `Gl2DiskTheory.arc` /
`FunctorialGl2Theory.ofArc` (`VacuumComparison`), its matching bends `ofArcBend` /
`arcRoundShift` (`ArcBend`), the unified `n`-input geometric split ball `splitInputs` /
`splitInner` / `splitOrder` (`MultiInputSplitBall`), and the split-presentation assembly
`DerivedGluingTheory.ofDiskEvaluatorSplitPresentations` (`KhovanovLasagnaAssembly`):

1. **Concrete equatorial unknot (`equatorialUnknot`)**: an explicit `FramedLink` in `S³ ⊂ E4`
   with `cone = {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0}` and unit-normalized transverse framing
   `x ↦ ‖x‖⁻¹ • (x 2, x 3)`, proving `unknot_cone` and `unknot_frame`.
2. **Shifted chain-map composition and `SphericalFunctoriality` on `ofArc`**:
   `FoamCat.shiftAddIso` and `FoamCat.Reduced.mapFromShift_comp` compose quantum-shifted
   reduced foam maps; `SphericalCobordism.isotopic_of_collarFixed` lifts collar-fixed filling
   isotopies directly to `SphericalCobordism.Isotopic`; `ArcSphericalPresentationLaws` packages
   the minimal presentation-level vacuum, radial-identity, composition, and filling-isotopy
   (with optional `π₁(SO(4))` inner-collar twist) laws to construct `SphericalFunctoriality`
   via `SignedSphericalMovies.mapCobordism_eq_of_isotopic`.
3. **Discharging `DiskBallEvaluator` at `CoherentDiskAlgebra.stationary (Gl2DiskTheory.arc P hT)`
   and assembling `DerivedGluingTheory k`**: `MultiSplitMovieData` automatically discharges the
   `n = 0` and `n = 1` sectors of `ClosedDiskMovies`, `SplitPresentations`, and
   `SplitPresentationCoherence`; `ArcDiskGluingInputs` wires `ofArcBend`, `arcRoundShift`,
   `ofArcBend_grade`, `equatorialUnknot`, `Gl2DiskTheory.oneArcParts`,
   `ClosedDiskMovies.op_cylinder`, and `ClosedDiskMovies.op_reindex` into
   `DerivedGluingTheory.ofDiskEvaluatorSplitPresentations`, together with an explicit
   specialization to `Pigments.laurent i hi` over any characteristic-zero field `k` (targeting
   `exists_derivedGluingTheory`).
-/

@[expose] public noncomputable section

namespace ExoticS4

open Set Metric Filter CategoryTheory Gl2 Gl2.Tangle Movie
open scoped Manifold ContDiff Topology TensorProduct

/-! ### Part 1: Concrete equatorial unknot `FramedLink` -/

section EquatorialUnknot

/-- Continuous linear projection onto the last two coordinates `(x 2, x 3)` of `E4`, giving the
transverse normal coordinates to the equatorial `(x 0, x 1)`-plane. -/
def equatorialNormalProj : E4 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 2, x 3]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }

@[simp] theorem equatorialNormalProj_apply (x : E4) :
    equatorialNormalProj x = WithLp.toLp 2 ![x 2, x 3] :=
  rfl

theorem equatorialNormalProj_eq_zero_iff (x : E4) :
    equatorialNormalProj x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E2 => v.ofLp 0) h
    have h1 := congrArg (fun v : E2 => v.ofLp 1) h
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨h2, h3⟩
    ext i
    fin_cases i <;> simp [h2, h3]

theorem equatorialNormalProj_surjective : Function.Surjective equatorialNormalProj := by
  intro v
  refine ⟨WithLp.toLp 2 ![0, 0, v 0, v 1], ?_⟩
  ext i
  fin_cases i <;> simp

/-- **The concrete equatorial unknot in `S³ ⊂ E4`** with product normal framing
(Lemma F:2.2, F l.1201–1212, 1539–1545): its cone is `{x ≠ 0 | x 2 = 0 ∧ x 3 = 0}` and its
scale-invariant defining map is `x ↦ ‖x‖⁻¹ • (x 2, x 3)`. -/
def equatorialUnknot : FramedLink where
  cone := {x : E4 | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0}
  f x := ‖x‖⁻¹ • equatorialNormalProj x
  smul_mem_cone t ht y := by
    have ht0 : t ≠ 0 := ht.ne'
    simp [ht0]
  f_smul t ht y := by
    have ht0 : t ≠ 0 := ht.ne'
    rw [norm_smul, Real.norm_of_nonneg ht.le, map_smul, smul_smul, mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ ht0, mul_one]
  zero_notMem h := h.1 rfl
  isClosed := by
    have heq : {x : E4 | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0} ∩ sphere (0 : E4) 1 =
        (equatorialNormalProj ⁻¹' {0}) ∩ sphere (0 : E4) 1 := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
        equatorialNormalProj_eq_zero_iff, mem_sphere_zero_iff_norm]
      refine ⟨fun ⟨⟨_, h2, h3⟩, hs⟩ => ⟨⟨h2, h3⟩, hs⟩, fun ⟨⟨h2, h3⟩, hs⟩ => ⟨⟨?_, h2, h3⟩, hs⟩⟩
      intro hx0
      rw [hx0, norm_zero] at hs
      exact zero_ne_one hs
    rw [heq]
    exact (isClosed_singleton.preimage equatorialNormalProj.continuous).inter isClosed_sphere
  f_eq_zero y hy := by
    rw [(equatorialNormalProj_eq_zero_iff y).mpr hy.2, smul_zero]
  smooth := by
    have hopen : IsOpen ({(0 : E4)}ᶜ : Set E4) := isClosed_singleton.isOpen_compl
    have hsub : {x : E4 | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0} ⊆ ({(0 : E4)}ᶜ : Set E4) :=
      fun _ hx => hx.1
    refine eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy => ?_
    have hy0 : y ≠ 0 := hy
    have hnorm : ContDiffAt ℝ ∞ (fun x : E4 => ‖x‖) y := contDiffAt_id.norm ℝ hy0
    exact (hnorm.inv (norm_ne_zero_iff.mpr hy0)).smul equatorialNormalProj.contDiff.contDiffAt
  zeros := by
    have hopen : IsOpen ({(0 : E4)}ᶜ : Set E4) := isClosed_singleton.isOpen_compl
    have hsub : {x : E4 | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0} ⊆ ({(0 : E4)}ᶜ : Set E4) :=
      fun _ hx => hx.1
    refine eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy hf0 => ?_
    have hy0 : y ≠ 0 := hy
    have hinv : (‖y‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hy0)
    have hproj : equatorialNormalProj y = 0 := (smul_eq_zero.mp hf0).resolve_left hinv
    exact ⟨hy0, (equatorialNormalProj_eq_zero_iff y).mp hproj⟩
  submersion y hy := by
    have hy0 : y ≠ 0 := hy.1
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    have hproj0 : equatorialNormalProj y = 0 := (equatorialNormalProj_eq_zero_iff y).mpr hy.2
    have hcd : ContDiffAt ℝ ∞ (fun x : E4 => ‖x‖⁻¹) y :=
      (contDiffAt_id.norm ℝ hy0).inv hyn
    have h1 := (hcd.differentiableAt (by simp)).hasFDerivAt.smul
      equatorialNormalProj.hasFDerivAt
    rw [hproj0, ContinuousLinearMap.smulRight_zero, add_zero] at h1
    rw [show fderiv ℝ (fun x : E4 => ‖x‖⁻¹ • equatorialNormalProj x) y =
        ‖y‖⁻¹ • equatorialNormalProj from h1.fderiv]
    intro v
    obtain ⟨w, hw⟩ := equatorialNormalProj_surjective v
    refine ⟨‖y‖ • w, ?_⟩
    change ‖y‖⁻¹ • equatorialNormalProj (‖y‖ • w) = v
    rw [map_smul, hw, smul_smul, inv_mul_cancel₀ hyn, one_smul]

/-- The cone of `equatorialUnknot` is the punctured `(x 0, x 1)`-plane (`unknot_cone`). -/
theorem equatorialUnknot_cone :
    equatorialUnknot.cone = {x : E4 | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0} :=
  rfl

/-- Explicit defining map of `equatorialUnknot`. -/
@[simp] theorem equatorialUnknot_f (x : E4) :
    equatorialUnknot.f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2) :=
  rfl

/-- The transverse framing germ of `equatorialUnknot` (`unknot_frame`). -/
theorem equatorialUnknot_frame :
    ∀ᶠ x in 𝓝ˢ equatorialUnknot.cone,
      equatorialUnknot.f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2) :=
  Eventually.of_forall fun _ => rfl

end EquatorialUnknot

/-! ### Part 2: Shifted chain-map composition and `SphericalFunctoriality` on `ofArc` -/

section ShiftedComposition

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Gl2.Tangle.FoamCat

open Web

variable {R k C : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Canonical object-level isomorphism identifying iterated quantum shifts with their sum. -/
def shiftAddObjIso (q₁ q₂ : ℤ) (X : FoamCat P k C) :
    shiftObj (shiftObj X q₂) q₁ ≅ shiftObj X (q₁ + q₂) where
  hom := ⟨Subtype.val (𝟙 X : X ⟶ X), (𝟙 X : X ⟶ X).property.of_eq (by dsimp [shiftObj]; ring)⟩
  inv := ⟨Subtype.val (𝟙 X : X ⟶ X), (𝟙 X : X ⟶ X).property.of_eq (by dsimp [shiftObj]; ring)⟩
  hom_inv_id := FoamCat.hom_ext <| by
    change Subtype.val (𝟙 X : X ⟶ X) ⬝ Subtype.val (𝟙 X : X ⟶ X) = Subtype.val (𝟙 X : X ⟶ X)
    exact congrArg Subtype.val (Category.id_comp (𝟙 X))
  inv_hom_id := FoamCat.hom_ext <| by
    change Subtype.val (𝟙 X : X ⟶ X) ⬝ Subtype.val (𝟙 X : X ⟶ X) = Subtype.val (𝟙 X : X ⟶ X)
    exact congrArg Subtype.val (Category.id_comp (𝟙 X))

/-- Canonical chain-complex isomorphism identifying iterated quantum shifts
`(shiftCx q₁).obj ((shiftCx q₂).obj N)` with `(shiftCx (q₁ + q₂)).obj N`. -/
def shiftAddIso (q₁ q₂ : ℤ) (N : Cx (FoamCat P k C)) :
    (shiftCx q₁).obj ((shiftCx q₂).obj N) ≅ (shiftCx (q₁ + q₂)).obj N :=
  Cx.coordinateIso _ _ (Equiv.refl _) (fun i => shiftAddObjIso q₁ q₂ (N.X.X i)) (fun _ => rfl)
    fun i j => FoamCat.hom_ext <|
      (congrArg Subtype.val (Category.comp_id (N.d i j))).trans
        (congrArg Subtype.val (Category.id_comp (N.d i j))).symm

/-- Composing two quantum-shifted chain maps along `shiftAddIso` composes their induced maps on
reduced foam homology (F l.1272–1302). -/
theorem Reduced.mapFromShift_comp (vacuum : Cx (FoamCat P k C)) {K L N : Cx (FoamCat P k C)}
    (q₁ q₂ : ℤ) (f : K ⟶ (shiftCx q₁).obj L) (g : L ⟶ (shiftCx q₂).obj N) :
    Reduced.mapFromShift vacuum (q₁ + q₂)
      (f ≫ (shiftCx q₁).map g ≫ (shiftAddIso q₁ q₂ N).hom) =
      (Reduced.mapFromShift vacuum q₂ g).comp (Reduced.mapFromShift vacuum q₁ f) := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := (Reduced.homComplex vacuum K).exists_cls ξ
  simp only [Reduced.mapFromShift, Reduced.shiftedChainClass, LinearMap.comp_apply,
    GComplex.Hom.mapH₂_cls]
  apply GComplex.cls_congr
  dsimp only [Reduced.homComp, GComplex.tensor]
  simp only [TensorProduct.lift.tmul]
  rw [← Reduced.homCompL_assoc]
  refine congrArg (fun u => Reduced.homCompL vacuum K N u x) ?_
  rw [← Reduced.homCompL_reduce]
  refine congrArg (Reduced.reduceHom K N).f ?_
  refine Eq.trans ?_ (FoamCat.homCompL_incl K L N q₁ q₂ f.f g.f).symm
  refine congrArg (FoamCat.homIncl K N (q₁ + q₂)) ?_
  refine Mat_.hom_ext _ _ fun i j => FoamCat.hom_ext ?_
  have hsum : ∀ {A B : FoamCat P k C} {ι : Type} [Fintype ι] (u : ι → (A ⟶ B)),
      (∑ t, u t).val = ∑ t, (u t).val := fun u =>
    map_sum (foamSub P k _ _ _).subtype u Finset.univ
  have hfg : ((f ≫ (shiftCx q₁).map g ≫ (shiftAddIso q₁ q₂ N).hom).f i j).val =
      ∑ t : L.X.ι, (f.f i t).val ⬝ (g.f t j).val := by
    rw [Cx.comp_f, Cx.comp_f, Mat_.comp_apply, hsum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcol : (((shiftCx q₁).map g).f ≫ (shiftAddIso q₁ q₂ N).hom.f) t j =
        ((shiftCx q₁).map g).f t j ≫ (shiftAddObjIso q₁ q₂ (N.X.X j)).hom :=
      MatIndex.comp_coordinateHom
        (M := ((shiftCx q₁).obj ((shiftCx q₂).obj N)).X)
        (N := ((shiftCx (q₁ + q₂)).obj N).X)
        (Q := ((shiftCx q₁).obj L).X)
        (Equiv.refl _) (fun s => shiftAddObjIso q₁ q₂ (N.X.X s))
        ((shiftCx q₁).map g).f t j
    rw [hcol]
    change (f.f i t).val ⬝ ((g.f t j).val ⬝ (shiftAddObjIso q₁ q₂ (N.X.X j)).hom.val) =
      (f.f i t).val ⬝ (g.f t j).val
    rw [show (g.f t j).val ⬝ (shiftAddObjIso q₁ q₂ (N.X.X j)).hom.val = (g.f t j).val from
      congrArg Subtype.val (Category.comp_id (g.f t j))]
  rw [hfg]
  change _ = (∑ t : L.X.ι, compQ q₁ q₂ (f.f i t) (g.f t j)).val
  rw [hsum]
  rfl

end Gl2.Tangle.FoamCat

end ShiftedComposition

section SphericalFunctorialityConstruction

namespace Movie.SphericalCobordism

/-- A filling isotopy between two collared spherical cobordisms that fixes both an inner collar
`‖y‖ ≤ a` (`1/2 < a`) and an outer collar `b ≤ ‖y‖` (`b < 1`) for all `t ∈ [0, 1]` is directly
a relative spherical cobordism isotopy `S₁.Isotopic S₂` (F l.582–601). -/
theorem isotopic_of_collarFixed {ℓ₀ ℓ₁ : FramedLink} {S₁ S₂ : SphericalCobordism ℓ₀ ℓ₁}
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin S₁.filling.n ≃ Fin S₂.filling.n}
    (hiso : S₁.filling.IsotopicAlong S₂.filling Φ e)
    (a b : ℝ) (ha : 1 / 2 < a) (hb : b < 1)
    (hcollar : ∀ t y, (‖y‖ ≤ a ∨ b ≤ ‖y‖) → Φ (t, y) = y) :
    S₁.Isotopic S₂ :=
  ⟨Φ, e, ⟨a, b, ha, hb, hcollar⟩, hiso.1, hiso.2.1, hiso.2.2.1, hiso.2.2.2.1, hiso.2.2.2.2⟩

end Movie.SphericalCobordism

namespace Movie.SignedSphericalMovies

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {Label : Type} {T : LocalTemplates P k Label}
  {B : DiagramBoundary Empty} {realizesLink : SphericalLinkRealization P k B}
  {G : SphericalMovieGeometry T B realizesLink} (M : SignedSphericalMovies G)

/-- A zero-degree presentation of any spherical cobordism `S : SphericalCobordism ℓ ℓ` whose
normalized chain map is homotopic to `FoamCat.zeroShiftIdentity` forces `M.mapCobordism S = id`. -/
theorem mapCobordism_eq_id_of_reading {ℓ : FramedLink} {S : SphericalCobordism ℓ ℓ}
    (m : G.Presentation ℓ ℓ 0) (hm : G.represents m S)
    (h : Cx.Homotopic
      ((G.film m).rawMap M.eventMap ≫ (G.targetNormalization ℓ 0).hom)
      (FoamCat.zeroShiftIdentity (G.diagram ℓ).diagram.complex)) :
    M.mapCobordism S = LinearMap.id :=
  (M.evaluate_eq_of_isotopic (.refl S) (G.presents ℓ ℓ S).choose_spec hm).trans
    ((FoamCat.Reduced.mapFromShift_homotopic Diagram.vacuum h).trans
      (FoamCat.Reduced.mapFromShift_zeroShiftIdentity _ _))

/-- A stationary zero-degree presentation of the radial cobordism induces the identity map. -/
theorem mapCobordism_radial_of_reading {ℓ : FramedLink}
    (m : G.Presentation ℓ ℓ 0) (hm : G.represents m (SphericalCobordism.radial ℓ))
    (h : Cx.Homotopic
      ((G.film m).rawMap M.eventMap ≫ (G.targetNormalization ℓ 0).hom)
      (FoamCat.zeroShiftIdentity (G.diagram ℓ).diagram.complex)) :
    M.mapCobordism (SphericalCobordism.radial ℓ) = LinearMap.id :=
  M.mapCobordism_eq_id_of_reading m hm h

/-- Presentation-level shifted composition induces composition of
`SignedSphericalMovies.mapCobordism` (F l.1272–1302). -/
theorem mapCobordism_comp_of_presentations {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    {S₁ : SphericalCobordism ℓ₀ ℓ₁} {S₂ : SphericalCobordism ℓ₁ ℓ₂}
    {q₁ q₂ : ℤ} (m₁ : G.Presentation ℓ₀ ℓ₁ q₁) (m₂ : G.Presentation ℓ₁ ℓ₂ q₂)
    (m₁₂ : G.Presentation ℓ₀ ℓ₂ (q₁ + q₂))
    (hm₁ : G.represents m₁ S₁) (hm₂ : G.represents m₂ S₂) (hm₁₂ : G.represents m₁₂ (S₁.comp S₂))
    (h : Cx.Homotopic
      ((G.film m₁₂).rawMap M.eventMap ≫ (G.targetNormalization ℓ₂ (q₁ + q₂)).hom)
      (((G.film m₁).rawMap M.eventMap ≫ (G.targetNormalization ℓ₁ q₁).hom) ≫
        (FoamCat.shiftCx q₁).map
          ((G.film m₂).rawMap M.eventMap ≫ (G.targetNormalization ℓ₂ q₂).hom) ≫
        (FoamCat.shiftAddIso q₁ q₂ (G.diagram ℓ₂).diagram.complex).hom)) :
    M.mapCobordism (S₁.comp S₂) = (M.mapCobordism S₂).comp (M.mapCobordism S₁) := by
  have h1 : M.mapCobordism S₁ = M.evaluate m₁ :=
    M.evaluate_eq_of_isotopic (.refl S₁) (G.presents ℓ₀ ℓ₁ S₁).choose_spec hm₁
  have h2 : M.mapCobordism S₂ = M.evaluate m₂ :=
    M.evaluate_eq_of_isotopic (.refl S₂) (G.presents ℓ₁ ℓ₂ S₂).choose_spec hm₂
  have h12 : M.mapCobordism (S₁.comp S₂) = M.evaluate m₁₂ :=
    M.evaluate_eq_of_isotopic (.refl (S₁.comp S₂)) (G.presents ℓ₀ ℓ₂ (S₁.comp S₂)).choose_spec hm₁₂
  rw [h12, h1, h2]
  exact (FoamCat.Reduced.mapFromShift_homotopic Diagram.vacuum h).trans
    (FoamCat.Reduced.mapFromShift_comp Diagram.vacuum q₁ q₂ _ _)

/-- A collar-fixed filling isotopy directly preserves `SignedSphericalMovies.mapCobordism` via
`SignedSphericalMovies.mapCobordism_eq_of_isotopic`. -/
theorem mapCobordism_eq_of_collarFixed {ℓ₀ ℓ₁ : FramedLink} {S₁ S₂ : SphericalCobordism ℓ₀ ℓ₁}
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin S₁.filling.n ≃ Fin S₂.filling.n}
    (hiso : S₁.filling.IsotopicAlong S₂.filling Φ e)
    (a b : ℝ) (ha : 1 / 2 < a) (hb : b < 1)
    (hcollar : ∀ t y, (‖y‖ ≤ a ∨ b ≤ ‖y‖) → Φ (t, y) = y) :
    M.mapCobordism S₁ = M.mapCobordism S₂ :=
  M.mapCobordism_eq_of_isotopic
    (SphericalCobordism.isotopic_of_collarFixed hiso a b ha hb hcollar)

/-- If `S₂` is relatively isotopic to `τ.comp S₁` for an inner-collar twist `τ` with a stationary
zero-degree presentation (such as the `π₁(SO(4))` sweep), then `mapCobordism S₁ = mapCobordism S₂`
via `SignedSphericalMovies.mapCobordism_eq_of_isotopic`. -/
theorem mapCobordism_eq_of_twist_isotopic {ℓ₀ ℓ₁ : FramedLink} {S₁ S₂ : SphericalCobordism ℓ₀ ℓ₁}
    (τ : SphericalCobordism ℓ₀ ℓ₀) (hiso : (τ.comp S₁).Isotopic S₂)
    (hcomp : M.mapCobordism (τ.comp S₁) = (M.mapCobordism S₁).comp (M.mapCobordism τ))
    (m : G.Presentation ℓ₀ ℓ₀ 0) (hm : G.represents m τ)
    (h : Cx.Homotopic
      ((G.film m).rawMap M.eventMap ≫ (G.targetNormalization ℓ₀ 0).hom)
      (FoamCat.zeroShiftIdentity (G.diagram ℓ₀).diagram.complex)) :
    M.mapCobordism S₁ = M.mapCobordism S₂ := by
  rw [← M.mapCobordism_eq_of_isotopic hiso, hcomp, M.mapCobordism_eq_id_of_reading m hm h,
    LinearMap.comp_id]

end Movie.SignedSphericalMovies

universe u v w

/-- Minimal presentation-level laws on a `SignedSphericalMovies` needed to discharge
`SphericalFunctoriality` (MWW Theorem 5.2; F l.582–605, 1272–1302):

1. `emptyDiagram`: the chosen diagram of `FramedLink.empty` is the reduced foam vacuum.
2. `radial_presentation`: every radial cobordism admits a zero-degree presentation homotopic to
   `FoamCat.zeroShiftIdentity`.
3. `comp_presentation`: canonical cobordism composition `S₁.comp S₂` is realized by shifted
   composition of presentations up to chain homotopy.
4. `filling_isotopic_or_twist`: every ambient filling isotopy between spherical cobordisms either
   lifts directly to `SphericalCobordism.Isotopic` or factors through an inner-collar twist `τ`
   (such as the `π₁(SO(4))` twist) with a stationary zero-degree presentation. -/
structure ArcSphericalPresentationLaws
    {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R} {Label : Type}
    {templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label}
    {closedBoundary : DiagramBoundary Empty}
    {realizesLink : SphericalLinkRealization P k closedBoundary}
    {spherical : SphericalMovieGeometry templates closedBoundary realizesLink}
    (signedMovies : SignedSphericalMovies spherical) where
  /-- The reference diagram complex of the empty link is `Diagram.vacuum`. -/
  emptyDiagram : (spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum
  /-- Every radial product cobordism admits a stationary zero-degree presentation. -/
  radial_presentation : ∀ ℓ : FramedLink,
    ∃ m : spherical.Presentation ℓ ℓ 0,
      spherical.represents m (SphericalCobordism.radial ℓ) ∧
      Cx.Homotopic
        ((spherical.film m).rawMap signedMovies.eventMap ≫
          (spherical.targetNormalization ℓ 0).hom)
        (FoamCat.zeroShiftIdentity (spherical.diagram ℓ).diagram.complex)
  /-- Canonical cobordism composition is realized by shifted composition of presentations. -/
  comp_presentation : ∀ {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂),
    ∃ (q₁ q₂ : ℤ) (m₁ : spherical.Presentation ℓ₀ ℓ₁ q₁)
      (m₂ : spherical.Presentation ℓ₁ ℓ₂ q₂)
      (m₁₂ : spherical.Presentation ℓ₀ ℓ₂ (q₁ + q₂)),
      spherical.represents m₁ S₁ ∧
      spherical.represents m₂ S₂ ∧
      spherical.represents m₁₂ (S₁.comp S₂) ∧
      Cx.Homotopic
        ((spherical.film m₁₂).rawMap signedMovies.eventMap ≫
          (spherical.targetNormalization ℓ₂ (q₁ + q₂)).hom)
        (((spherical.film m₁).rawMap signedMovies.eventMap ≫
            (spherical.targetNormalization ℓ₁ q₁).hom) ≫
          (FoamCat.shiftCx q₁).map
            ((spherical.film m₂).rawMap signedMovies.eventMap ≫
              (spherical.targetNormalization ℓ₂ q₂).hom) ≫
          (FoamCat.shiftAddIso q₁ q₂ (spherical.diagram ℓ₂).diagram.complex).hom)
  /-- Ambient filling isotopy lifts to `SphericalCobordism.Isotopic`, up to an inner-collar twist
  with a stationary zero-degree presentation. -/
  filling_isotopic_or_twist : ∀ {ℓ₀ ℓ₁ : FramedLink} {S₁ S₂ : SphericalCobordism ℓ₀ ℓ₁},
    S₁.filling.Isotopic S₂.filling →
      S₁.Isotopic S₂ ∨
        ∃ (τ : SphericalCobordism ℓ₀ ℓ₀) (m : spherical.Presentation ℓ₀ ℓ₀ 0),
          (τ.comp S₁).Isotopic S₂ ∧
          spherical.represents m τ ∧
          Cx.Homotopic
            ((spherical.film m).rawMap signedMovies.eventMap ≫
              (spherical.targetNormalization ℓ₀ 0).hom)
            (FoamCat.zeroShiftIdentity (spherical.diagram ℓ₀).diagram.complex)

namespace ArcSphericalPresentationLaws

variable {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {Label : Type}
  {templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label}
  {closedBoundary : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k closedBoundary}
  {spherical : SphericalMovieGeometry templates closedBoundary realizesLink}
  {signedMovies : SignedSphericalMovies spherical}

/-- Build `ArcSphericalPresentationLaws` when filling isotopies lift directly to relative
spherical cobordism isotopies. -/
theorem ofIsotopicLift
    (emptyDiagram : (spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (radial_presentation : ∀ ℓ : FramedLink,
      ∃ m : spherical.Presentation ℓ ℓ 0,
        spherical.represents m (SphericalCobordism.radial ℓ) ∧
        Cx.Homotopic
          ((spherical.film m).rawMap signedMovies.eventMap ≫
            (spherical.targetNormalization ℓ 0).hom)
          (FoamCat.zeroShiftIdentity (spherical.diagram ℓ).diagram.complex))
    (comp_presentation : ∀ {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
      (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂),
      ∃ (q₁ q₂ : ℤ) (m₁ : spherical.Presentation ℓ₀ ℓ₁ q₁)
        (m₂ : spherical.Presentation ℓ₁ ℓ₂ q₂)
        (m₁₂ : spherical.Presentation ℓ₀ ℓ₂ (q₁ + q₂)),
        spherical.represents m₁ S₁ ∧
        spherical.represents m₂ S₂ ∧
        spherical.represents m₁₂ (S₁.comp S₂) ∧
        Cx.Homotopic
          ((spherical.film m₁₂).rawMap signedMovies.eventMap ≫
            (spherical.targetNormalization ℓ₂ (q₁ + q₂)).hom)
          (((spherical.film m₁).rawMap signedMovies.eventMap ≫
              (spherical.targetNormalization ℓ₁ q₁).hom) ≫
            (FoamCat.shiftCx q₁).map
              ((spherical.film m₂).rawMap signedMovies.eventMap ≫
                (spherical.targetNormalization ℓ₂ q₂).hom) ≫
            (FoamCat.shiftAddIso q₁ q₂ (spherical.diagram ℓ₂).diagram.complex).hom))
    (filling_lift : ∀ {ℓ₀ ℓ₁ : FramedLink} {S₁ S₂ : SphericalCobordism ℓ₀ ℓ₁},
      S₁.filling.Isotopic S₂.filling → S₁.Isotopic S₂) :
    ArcSphericalPresentationLaws signedMovies where
  emptyDiagram := emptyDiagram
  radial_presentation := radial_presentation
  comp_presentation := comp_presentation
  filling_isotopic_or_twist h := .inl (filling_lift h)

/-- Discharge `SphericalFunctoriality` on any `FunctorialGl2Theory k` from presentation-level
laws on its `signedMovies` (C1.movie; MWW Theorem 5.2; F l.1272–1302). -/
theorem toSphericalFunctorialityOf {k : Type} [Field k] (T : FunctorialGl2Theory.{u, v, w} k)
    (L : ArcSphericalPresentationLaws T.signedMovies) :
    SphericalFunctoriality T where
  emptyDiagram := L.emptyDiagram
  radial_id ℓ := by
    obtain ⟨m, hm, h⟩ := L.radial_presentation ℓ
    exact T.signedMovies.mapCobordism_radial_of_reading m hm h
  comp_map S₁ S₂ := by
    obtain ⟨q₁, q₂, m₁, m₂, m₁₂, hm₁, hm₂, hm₁₂, h⟩ := L.comp_presentation S₁ S₂
    exact T.signedMovies.mapCobordism_comp_of_presentations m₁ m₂ m₁₂ hm₁ hm₂ hm₁₂ h
  filling_isotopic {ℓ₀ ℓ₁} {S₁ S₂} hiso := by
    rcases L.filling_isotopic_or_twist hiso with h | ⟨τ, m, hτ, hm, hhom⟩
    · exact T.signedMovies.mapCobordism_eq_of_isotopic h
    · obtain ⟨q₁, q₂, m₁, m₂, m₁₂, hm₁, hm₂, hm₁₂, hc⟩ := L.comp_presentation τ S₁
      exact T.signedMovies.mapCobordism_eq_of_twist_isotopic τ hτ
        (T.signedMovies.mapCobordism_comp_of_presentations m₁ m₂ m₁₂ hm₁ hm₂ hm₁₂ hc) m hm hhom

/-- Discharge `SphericalFunctoriality` directly on `FunctorialGl2Theory.ofArc`
(C1.movie; MWW Theorem 5.2; F l.1272–1302). -/
theorem toSphericalFunctoriality (L : ArcSphericalPresentationLaws signedMovies)
    (hT : Transcendental k P.teeVal) :
    SphericalFunctoriality
      (FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink spherical
        signedMovies) :=
  toSphericalFunctorialityOf _ L

end ArcSphericalPresentationLaws

end SphericalFunctorialityConstruction

/-! ### Part 3: Multi-input split movies, `ArcDiskGluingInputs`, `DiskBallEvaluator`, and
`DerivedGluingTheory` assembly -/

section ArcDiskGluingAssembly

variable {k : Type} [Field k]

/-- Multi-input (`n ≥ 2`) split-link presentations and exterior spherical cobordisms over the
unified geometric split ball `ClosedDiskMovies.splitInputs` / `splitInner` / `splitOrder`.
The `n = 0` and `n = 1` sectors are discharged automatically from `T.nullaryPresentationOf`,
`T.unaryPresentation`, `ClosedDiskMovies.nullaryExteriorUnnormalized`, and
`ClosedDiskMovies.oneInputExterior` (MWW l.1045–1095; F l.1287–1302). -/
structure MultiSplitMovieData (T : FunctorialGl2Theory.{0, 0, 0} k)
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) where
  /-- Split-link diagram presentations for `n ≥ 2` inputs. -/
  presMulti : ∀ {n : ℕ}, 2 ≤ n → (links : Fin n → FramedLink) →
    T.SplitLinkPresentation links (ClosedDiskMovies.splitInputs links)
  /-- Exterior spherical cobordisms for `n ≥ 2`-input ball fillings. -/
  exteriorMulti : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ), 2 ≤ B.n →
    SphericalCobordism (ClosedDiskMovies.splitInputs B.link) ℓ
  /-- Presentation witnesses for `n ≥ 2`-input ball fillings. -/
  presentsMulti : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (h : 2 ≤ B.n),
    (exteriorMulti B h).presentsBall (ClosedDiskMovies.splitInner B.link)
      { B with label := fun i => some i }

namespace MultiSplitMovieData

variable {T : FunctorialGl2Theory.{0, 0, 0} k}
  {emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum}
  (M : MultiSplitMovieData T emptyDiagram)

/-- Unified `n`-input split-link presentation for every `n : ℕ`. -/
def pres : ∀ {n : ℕ} (links : Fin n → FramedLink),
    T.SplitLinkPresentation links (ClosedDiskMovies.splitInputs links)
  | 0, links => T.nullaryPresentationOf rfl links emptyDiagram
  | 1, links => T.unaryPresentation links
  | n + 2, links => M.presMulti (by omega : 2 ≤ n + 2) links

/-- Unified exterior spherical cobordism for every ball filling `B`, matching
`nullaryExteriorUnnormalized` at `n = 0` and `oneInputExterior` at `n = 1`. -/
def exterior {ℓ : FramedLink} :
    (B : BallFilling (fun _ => Unit) ℓ) →
      SphericalCobordism (ClosedDiskMovies.splitInputs B.link) ℓ
  | ⟨0, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ =>
      ClosedDiskMovies.nullaryExteriorUnnormalized
        ⟨0, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ rfl
  | ⟨1, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ =>
      ClosedDiskMovies.oneInputExterior
        ⟨1, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ rfl
  | ⟨n + 2, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ =>
      M.exteriorMulti
        ⟨n + 2, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ (Nat.le_add_left 2 n)

/-- Every unified exterior cobordism presents `B` via `ClosedDiskMovies.splitInner`. -/
theorem presents {ℓ : FramedLink} :
    ∀ (B : BallFilling (fun _ => Unit) ℓ),
      (M.exterior B).presentsBall (ClosedDiskMovies.splitInner B.link)
        { B with label := fun i => some i }
  | ⟨0, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ =>
      ClosedDiskMovies.nullaryExteriorUnnormalized_presents
        ⟨0, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ rfl
  | ⟨1, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ =>
      ClosedDiskMovies.oneInputExterior_presents
        ⟨1, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ rfl
  | ⟨n + 2, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ =>
      M.presentsMulti
        ⟨n + 2, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩ (Nat.le_add_left 2 n)

/-- Assemble `ClosedDiskMovies G` from `MultiSplitMovieData` whenever `T.toGl2DiskTheory = G`. -/
def toClosedDiskMovies {G : Gl2DiskTheory k} (hG : T.toGl2DiskTheory = G) :
    ClosedDiskMovies G where
  signed := T
  disks_eq := hG
  inputs := ClosedDiskMovies.splitInputs
  inner := ClosedDiskMovies.splitInner
  inner_unitBall := ClosedDiskMovies.splitInner_unitBall
  order := ClosedDiskMovies.splitOrder
  inner_label := ClosedDiskMovies.splitInner_label
  inner_link := ClosedDiskMovies.splitInner_link
  states links := (M.pres links).states
  exterior := M.exterior
  presents := M.presents
  empty_inputs := ClosedDiskMovies.splitInputs_elim0
  empty_reference := emptyDiagram
  empty_states := nullaryPresentation_empty_states T emptyDiagram

/-- The `ClosedDiskMovies.SplitPresentations` witness is automatic by definition. -/
def toSplitPresentations {G : Gl2DiskTheory k} (hG : T.toGl2DiskTheory = G) :
    (M.toClosedDiskMovies hG).SplitPresentations where
  pres := M.pres
  states_eq _ := rfl

/-- Deduce `SplitPresentationCoherence` given `MultiSplitMovieData`, `F : SphericalFunctoriality T`,
and the multi-input (`n ≥ 2`) isotopy and grafting compatibility hypotheses (`isotopy_compat`,
`graft_compat`); the `n ≤ 1` cases follow from `SmallDiskMovieLaws`. -/
theorem toCoherence {G : Gl2DiskTheory k} (hG : T.toGl2DiskTheory = G)
    (F : SphericalFunctoriality T)
    (isotopy_compat : ∀ {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ), 2 ≤ B.n →
      ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
        (h : B.IsotopicAlong B' Φ e),
        T.cobordismMap (M.exterior B) =
          (T.cobordismMap (M.exterior B')).comp
            (FunctorialGl2Theory.SplitLinkPresentation.permIsoMap e h.link_eq
              (M.pres B.link) (M.pres B'.link)))
    (graft_compat : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (i : Fin B.n)
      (G₀ : BallFilling (fun _ => Unit) (B.link i)) (B' : BallFilling (fun _ => Unit) ℓ),
      (2 ≤ B.n ∨ 2 ≤ G₀.n) → G₀.IsInUnitBall →
      ∀ {p : Fin B'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G₀.n}
        (hs : B.IsSubstAlong i G₀ B' p),
        T.cobordismMap (M.exterior B') =
          (T.cobordismMap (M.exterior B)).comp
            (FunctorialGl2Theory.SplitLinkPresentation.substHomologyMap i p hs.link_eq
              (M.pres B.link) (M.pres G₀.link) (M.exterior G₀) (M.pres B'.link))) :
    SplitPresentationCoherence F (M.toSplitPresentations hG).toFamily :=
  SplitPresentationCoherence.ofClosedDiskMovies (M.toClosedDiskMovies hG)
    (M.toSplitPresentations hG) F
    HEq.rfl
    (fun _ => rfl)
    (fun links x => heq_of_eq (T.unaryPresentation_states_tprod links x))
    (fun _ => HEq.rfl)
    isotopy_compat
    graft_compat

end MultiSplitMovieData

/-- **Unified gluing inputs for the arc disk theory `Gl2DiskTheory.arc P hT`**
(nodes C3, C1.movie, C5a; F Theorem 1.1, l.237–287, 1181–1302).

Packages the movie geometry (`templates`, `spherical`, `signedMovies`), the presentation-level
functoriality laws (`ArcSphericalPresentationLaws`), the rounded matching links with
canonical empty and equatorial cases and chain comparisons of the positive-arity diagrams, and the
`n ≥ 2` multi-input split data and coherence.
All algebraic disk theory, vacuum comparison, matching bends (`arcBendToComplex`, `arcRoundShift`,
`arcBendToComplex_grade`), equatorial unknot framing (`unknot_cone`, `unknot_frame`), one-arc
splitting (`Gl2DiskTheory.oneArcParts`), stationary disk turn (`CoherentDiskAlgebra.stationary`),
`n ≤ 1` ball readings, cylinder law (`ClosedDiskMovies.op_cylinder`), and Koszul reindexing
(`ClosedDiskMovies.op_reindex`) are discharged automatically. -/
structure ArcDiskGluingInputs {R k : Type} [CommRing R] [Field k] [Algebra k R]
    [Invertible (2 : R)] (P : Pigments R) (hT : Transcendental k P.teeVal) where
  /-- Label type carried by decorated movie coupons. -/
  Label : Type
  /-- Local framed geometric templates for movie generators. -/
  templates : LocalTemplates.{0, 0, 0, 0, 0, 0} P k Label
  /-- Empty planar boundary word used by closed link diagrams. -/
  closedBoundary : DiagramBoundary Empty
  /-- Geometric realization of spherical links (GM.1). -/
  realizesLink : SphericalLinkRealization P k closedBoundary
  /-- Spherical movie geometry (GM.1–GM.4). -/
  spherical : SphericalMovieGeometry templates closedBoundary realizesLink
  /-- Signed movie evaluator and local comparisons (K.4, K.7). -/
  signedMovies : SignedSphericalMovies spherical
  /-- Presentation-level vacuum, radial-identity, composition, and filling-isotopy laws. -/
  presentationLaws : ArcSphericalPresentationLaws signedMovies
  /-- Rounded boundary link assigned to each positive-arity pair of matching generators. -/
  roundPositive : ∀ {m : ℕ}, Matching (m + 1) → Matching (m + 1) → FramedLink
  /-- The one-arc self-closure is the concrete equatorial unknot. -/
  round_oneArc : roundPositive Matching.oneArc Matching.oneArc = equatorialUnknot
  /-- At positive arity the flat matching complex is compared with the chosen spherical complex. -/
  round_positive_equiv : ∀ {m : ℕ} (a b : Matching (m + 1)),
    Cx.HEquiv (Gl2DiskTheory.arcRoundedDiagram P a b).complex
      (spherical.diagram (roundPositive a b)).diagram.complex
  /-- Multi-input (`n ≥ 2`) split-link presentations and exterior spherical cobordisms. -/
  multiSplit : MultiSplitMovieData
    (FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink spherical signedMovies)
    presentationLaws.emptyDiagram
  /-- Multi-input (`n ≥ 2`) exterior cobordism compatibility with geometric ball isotopies. -/
  isotopy_compat : ∀ {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ), 2 ≤ B.n →
    ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
      (h : B.IsotopicAlong B' Φ e),
      let T := FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink spherical
        signedMovies
      T.cobordismMap (multiSplit.exterior B) =
        (T.cobordismMap (multiSplit.exterior B')).comp
          (FunctorialGl2Theory.SplitLinkPresentation.permIsoMap e h.link_eq
            (multiSplit.pres B.link) (multiSplit.pres B'.link))
  /-- Multi-input (`2 ≤ B.n ∨ 2 ≤ G₀.n`) exterior cobordism compatibility with ball grafting. -/
  graft_compat : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (i : Fin B.n)
    (G₀ : BallFilling (fun _ => Unit) (B.link i)) (B' : BallFilling (fun _ => Unit) ℓ),
    (2 ≤ B.n ∨ 2 ≤ G₀.n) → G₀.IsInUnitBall →
    ∀ {p : Fin B'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G₀.n}
      (hs : B.IsSubstAlong i G₀ B' p),
      let T := FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink spherical
        signedMovies
      T.cobordismMap (multiSplit.exterior B') =
        (T.cobordismMap (multiSplit.exterior B)).comp
          (FunctorialGl2Theory.SplitLinkPresentation.substHomologyMap i p hs.link_eq
            (multiSplit.pres B.link) (multiSplit.pres G₀.link) (multiSplit.exterior G₀)
            (multiSplit.pres B'.link))

namespace ArcDiskGluingInputs

variable {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {hT : Transcendental k P.teeVal}
  (I : ArcDiskGluingInputs P hT)

/-- The `FunctorialGl2Theory k` built by `FunctorialGl2Theory.ofArc`. -/
def toFunctorialGl2Theory : FunctorialGl2Theory.{0, 0, 0} k :=
  FunctorialGl2Theory.ofArc P hT I.templates I.closedBoundary I.realizesLink I.spherical
    I.signedMovies

/-- The discharged `SphericalFunctoriality` on `I.toFunctorialGl2Theory`. -/
theorem toSphericalFunctoriality : SphericalFunctoriality I.toFunctorialGl2Theory :=
  I.presentationLaws.toSphericalFunctoriality hT

/-- The assembled `ClosedDiskMovies` for `Gl2DiskTheory.arc P hT`. -/
def toClosedDiskMovies : ClosedDiskMovies (Gl2DiskTheory.arc P hT) :=
  I.multiSplit.toClosedDiskMovies rfl

/-- The `SplitPresentations` witness for `I.toClosedDiskMovies`. -/
def toSplitPresentations : I.toClosedDiskMovies.SplitPresentations :=
  I.multiSplit.toSplitPresentations rfl

/-- The discharged `SplitPresentationCoherence` for `I.toSplitPresentations`. -/
theorem toSplitPresentationCoherence :
    SplitPresentationCoherence I.toSphericalFunctoriality I.toSplitPresentations.toFamily :=
  I.multiSplit.toCoherence rfl I.toSphericalFunctoriality I.isotopy_compat I.graft_compat

/-- All five `KhovanovLasagnaLaws` discharged via `KhovanovLasagnaLaws.ofSplitPresentations`. -/
theorem toKhovanovLasagnaLaws : KhovanovLasagnaLaws I.toSplitPresentations.toBallReadings :=
  KhovanovLasagnaLaws.ofSplitPresentations I.toSphericalFunctoriality
    I.toSplitPresentationCoherence

/-- The geometric rounding uses the canonical empty link at arity zero
(F l.1203–1206, 1287–1298). -/
def round {m : ℕ} (a b : Matching m) : FramedLink :=
  match m with
  | 0 => FramedLink.empty
  | _ + 1 => I.roundPositive a b

/-- The chain comparison for the matching bend (F l.1201–1211, 1287–1298).
At zero arity use the actual relabelling cylinder to the canonical vacuum. -/
def roundComplexEquiv {m : ℕ} (a b : Matching m) :
    Cx.HEquiv (Gl2DiskTheory.arcRoundedDiagram P a b).complex
      (I.spherical.diagram (I.round a b)).diagram.complex :=
  match m with
  | 0 => Cx.HEquiv.ofIso (Gl2DiskTheory.arcRoundedVacuumIso P a b ≪≫
      eqToIso I.presentationLaws.emptyDiagram.symm)
  | _ + 1 => I.round_positive_equiv a b

/-- The matching bend on the actual rounded-link homology (F l.1229–1231). -/
def bend {m : ℕ} (a b : Matching m) :
    (((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).H ≃ₗ[k]
      I.toFunctorialGl2Theory.linkHomology (I.round a b) :=
  Gl2DiskTheory.arcBendToComplex P hT a b (I.roundComplexEquiv a b)

/-- The matching bend identifies homogeneous summands with quantum shift minus m
(F l.1229–1231). -/
theorem bend_grade {m : ℕ} (a b : Matching m) (h q : ℤ) :
    ((((Gl2DiskTheory.arc P hT).disk m).Hom ((Gl2DiskTheory.arc P hT).web a)
        ((Gl2DiskTheory.arc P hT).web b)).Hdeg h q).map (I.bend a b).toLinearMap =
      (I.toFunctorialGl2Theory.linkComplex (I.round a b)).Hdeg h
        (q + Gl2DiskTheory.arcRoundShift a b) :=
  Gl2DiskTheory.arcBendToComplex_grade P hT a b (I.roundComplexEquiv a b) h q

/-- The `DiskTurnBallReadings` at the stationary disk turn of `Gl2DiskTheory.arc P hT`, wiring
`arcBendToComplex`, `arcRoundShift`, `equatorialUnknot`, `Gl2DiskTheory.oneArcParts`,
`ClosedDiskMovies.op_cylinder`, and `ClosedDiskMovies.op_reindex`
(F l.1201–1212, 1272–1302, 1539–1545). -/
def toDiskTurnBallReadings :
    DiskTurnBallReadings (CoherentDiskAlgebra.stationary (Gl2DiskTheory.arc P hT)).turn where
  toClosedDiskMovies := I.toClosedDiskMovies
  round := I.round
  unknot_cone := by simpa only [round, I.round_oneArc] using equatorialUnknot_cone
  unknot_frame := by simpa only [round, I.round_oneArc] using equatorialUnknot_frame
  bend a b := I.bend a b
  roundShift := Gl2DiskTheory.arcRoundShift
  bend_grade := I.bend_grade
  turnedBend a b := I.bend a b
  turn_eq a b x := congrArg (I.bend a b) (GComplex.Hom.mapH_id _ x)
  oneArcParts := (Gl2DiskTheory.arc P hT).oneArcParts
  oneArcParts_apply := (Gl2DiskTheory.arc P hT).oneArcParts_apply
  cylinder_eq c x :=
    I.toClosedDiskMovies.op_cylinder I.toSplitPresentations.states_mem_grade
      I.toSplitPresentations.toBallReadings I.toSplitPresentations.represents_splitReading
      I.toKhovanovLasagnaLaws c x
  reindex_op B e h q v hv :=
    I.toClosedDiskMovies.op_reindex I.toSplitPresentations.states_mem_grade
      I.toSplitPresentations.toBallReadings I.toSplitPresentations.represents_splitReading
      I.toKhovanovLasagnaLaws B e h q v hv

/-- **Discharged `DiskBallEvaluator`** at
`CoherentDiskAlgebra.stationary (Gl2DiskTheory.arc P hT)`. -/
def toDiskBallEvaluator :
    DiskBallEvaluator (CoherentDiskAlgebra.stationary (Gl2DiskTheory.arc P hT)) :=
  ⟨I.toDiskTurnBallReadings⟩

/-- Conditional `DerivedGluingTheory k` assembly given `I : ArcDiskGluingInputs P hT`
(which supplies the spherical presentation laws, multi-split movie data, and `n ≥ 2`
isotopy/grafting compatibility) via `DerivedGluingTheory.ofDiskEvaluatorSplitPresentations`
(nodes C3, C1.movie, C5a; F Theorem 1.1, l.237–287, 1181–1302). -/
def toDerivedGluingTheory : DerivedGluingTheory k :=
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations I.toDiskBallEvaluator
    I.toSplitPresentations I.toSphericalFunctoriality I.toSplitPresentationCoherence

@[simp] theorem toDerivedGluingTheory_gl2 :
    I.toDerivedGluingTheory.gl2 = Gl2DiskTheory.arc P hT :=
  rfl

@[simp] theorem toDerivedGluingTheory_disks :
    I.toDerivedGluingTheory.disks = CoherentDiskAlgebra.stationary (Gl2DiskTheory.arc P hT) :=
  rfl

@[simp] theorem toDerivedGluingTheory_lasagna :
    I.toDerivedGluingTheory.lasagna =
      khovanovLasagnaTheoryOfSplitPresentations I.toSphericalFunctoriality
        I.toSplitPresentationCoherence :=
  rfl

theorem toDerivedGluingTheory_eval_emptyBall :
    I.toDerivedGluingTheory.lasagna.algebra.ev
        (Filling.emptyBall I.toFunctorialGl2Theory.linkHomology) =
      (I.toFunctorialGl2Theory.emptyLinkEquivVacuum I.presentationLaws.emptyDiagram).symm
        I.toFunctorialGl2Theory.vacuumClass :=
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations_eval_emptyBall I.toDiskBallEvaluator
    I.toSplitPresentations I.toSphericalFunctoriality I.toSplitPresentationCoherence

theorem toDerivedGluingTheory_shell {ℓ ℓ' : FramedLink} (c : SphericalCobordism ℓ ℓ') :
    c.eval I.toDerivedGluingTheory.lasagna.algebra = I.toFunctorialGl2Theory.cobordismMap c :=
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations_shell I.toDiskBallEvaluator
    I.toSplitPresentations I.toSphericalFunctoriality I.toSplitPresentationCoherence c

theorem toDerivedGluingTheory_radial {ℓ : FramedLink}
    (B : BallFilling I.toFunctorialGl2Theory.linkHomology ℓ)
    (v : I.toFunctorialGl2Theory.linkHomology ℓ) (h : B.IsRadial v) :
    I.toDerivedGluingTheory.lasagna.algebra.ev B = v :=
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations_radial I.toDiskBallEvaluator
    I.toSplitPresentations I.toSphericalFunctoriality I.toSplitPresentationCoherence B v h

theorem toDerivedGluingTheory_isotopic {ℓ : FramedLink}
    (B B' : BallFilling I.toFunctorialGl2Theory.linkHomology ℓ) {ε : ℤˣ}
    (h : B.SignedIsotopy I.toFunctorialGl2Theory.linkGrade B' ε) :
    I.toDerivedGluingTheory.lasagna.algebra.ev B =
      ((ε : ℤ) : k) • I.toDerivedGluingTheory.lasagna.algebra.ev B' :=
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations_isotopic I.toDiskBallEvaluator
    I.toSplitPresentations I.toSphericalFunctoriality I.toSplitPresentationCoherence B B' h

theorem toDerivedGluingTheory_graft {ℓ : FramedLink}
    (B : BallFilling I.toFunctorialGl2Theory.linkHomology ℓ) (i : Fin B.n)
    (B₀ : BallFilling I.toFunctorialGl2Theory.linkHomology (B.link i))
    (B' : BallFilling I.toFunctorialGl2Theory.linkHomology ℓ) {ε : ℤˣ}
    (hB₀ : B₀.IsInUnitBall)
    (h : B.SignedSubst I.toFunctorialGl2Theory.linkGrade i B₀ B' ε)
    (hv : I.toDerivedGluingTheory.lasagna.algebra.ev B₀ = B.label i) :
    I.toDerivedGluingTheory.lasagna.algebra.ev B =
      ((ε : ℤ) : k) • I.toDerivedGluingTheory.lasagna.algebra.ev B' :=
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations_graft I.toDiskBallEvaluator
    I.toSplitPresentations I.toSphericalFunctoriality I.toSplitPresentationCoherence
    B i B₀ B' hB₀ h hv

theorem toDerivedGluingTheory_reindex_ball {ℓ : FramedLink}
    (B : BallFilling I.toFunctorialGl2Theory.linkHomology ℓ) (e : Equiv.Perm (Fin B.n))
    (h q : Fin B.n → ℤ)
    (homogeneous : ∀ i,
      B.label i ∈ (I.toFunctorialGl2Theory.linkComplex (B.link i)).Hdeg (h i) (q i)) :
    I.toDerivedGluingTheory.lasagna.algebra.ev (B.reindex e) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) •
        I.toDerivedGluingTheory.lasagna.algebra.ev B :=
  DerivedGluingTheory.ofDiskEvaluatorSplitPresentations_reindex_ball I.toDiskBallEvaluator
    I.toSplitPresentations I.toSphericalFunctoriality I.toSplitPresentationCoherence
    B e h q homogeneous

end ArcDiskGluingInputs

/-- Direct constructor of `DerivedGluingTheory k` from `ArcDiskGluingInputs`. -/
def DerivedGluingTheory.ofArcDiskGluingInputs {R k : Type} [CommRing R] [Field k] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (I : ArcDiskGluingInputs P hT) : DerivedGluingTheory k :=
  I.toDerivedGluingTheory

/-- Existence reduction for node C3 from `ArcDiskGluingInputs` over any transcendental pigments. -/
theorem nonempty_derivedGluingTheory_of_arcInputs {R k : Type} [CommRing R] [Field k] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (h : Nonempty (ArcDiskGluingInputs P hT)) : Nonempty (DerivedGluingTheory k) :=
  h.map ArcDiskGluingInputs.toDerivedGluingTheory

/-! ### Part 4: Specialization to `Pigments.laurent i hi` over any char-0 field `k` -/

section LaurentSpecialization

/-- `2` is invertible in `AlgebraicClosure k` over any characteristic-zero field `k`. -/
@[instance_reducible]
def algebraicClosureInvertibleTwo (k : Type) [Field k] [CharZero k] :
    Invertible (2 : AlgebraicClosure k) :=
  invertibleOfNonzero two_ne_zero

/-- `2` is invertible in `LaurentPolynomial (AlgebraicClosure k)` over any characteristic-zero
field `k`. -/
@[instance_reducible]
def laurentInvertibleTwo (k : Type) [Field k] [CharZero k] :
    Invertible (2 : LaurentPolynomial (AlgebraicClosure k)) :=
  letI := algebraicClosureInvertibleTwo k
  (Invertible.map (LaurentPolynomial.C (R := AlgebraicClosure k)) 2).copy _
    (map_ofNat (LaurentPolynomial.C (R := AlgebraicClosure k)) 2).symm

/-- Every characteristic-zero field `k` admits a square root `i` of `-1` in `AlgebraicClosure k`
whose Laurent pigments `Pigments.laurent i hi` have transcendental `T` over `k`
(F l.1181–1247, 1287–1298). -/
theorem exists_laurentPigments (k : Type) [Field k] [CharZero k] :
    ∃ (i : AlgebraicClosure k) (hi : i ^ 2 = -1),
      letI := laurentInvertibleTwo k
      Transcendental k (Pigments.laurent i hi).teeVal := by
  let _ := algebraicClosureInvertibleTwo k
  let _ := laurentInvertibleTwo k
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure k, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
  exact ⟨i, hi, Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective⟩

/-- Construct `DerivedGluingTheory k` directly from `ArcDiskGluingInputs` specialized to
`Pigments.laurent i hi` over any characteristic-zero field `k`. -/
def DerivedGluingTheory.ofLaurentArcInputs (k : Type) [Field k] [CharZero k]
    (i : AlgebraicClosure k) (hi : i ^ 2 = -1)
    (I : letI := algebraicClosureInvertibleTwo k
      letI := laurentInvertibleTwo k
      ArcDiskGluingInputs (k := k) (Pigments.laurent i hi)
        (Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective)) :
    DerivedGluingTheory k :=
  letI := laurentInvertibleTwo k
  I.toDerivedGluingTheory

/-- **Char-0 reduction of `exists_derivedGluingTheory` (`Theory.lean:601`)**: over any
characteristic-zero field `k`, `Nonempty (DerivedGluingTheory k)` follows from
`ArcDiskGluingInputs` at `Pigments.laurent i hi` for any square root `i` of `-1` in
`AlgebraicClosure k`. -/
theorem nonempty_derivedGluingTheory_of_exists_laurentArcInputs (k : Type) [Field k] [CharZero k]
    (h : ∃ (i : AlgebraicClosure k) (hi : i ^ 2 = -1),
      letI := algebraicClosureInvertibleTwo k
      letI := laurentInvertibleTwo k
      Nonempty (ArcDiskGluingInputs (k := k) (Pigments.laurent i hi)
        (Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective))) :
    Nonempty (DerivedGluingTheory k) := by
  obtain ⟨i, hi, ⟨I⟩⟩ := h
  exact ⟨DerivedGluingTheory.ofLaurentArcInputs k i hi I⟩

/-- Universal-in-`i` variant of `nonempty_derivedGluingTheory_of_exists_laurentArcInputs`,
choosing `i : AlgebraicClosure k` with `i ^ 2 = -1` automatically via `IsAlgClosed`. -/
theorem nonempty_derivedGluingTheory_of_laurentArcInputs (k : Type) [Field k] [CharZero k]
    (h : ∀ (i : AlgebraicClosure k) (hi : i ^ 2 = -1),
      letI := algebraicClosureInvertibleTwo k
      letI := laurentInvertibleTwo k
      Nonempty (ArcDiskGluingInputs (k := k) (Pigments.laurent i hi)
        (Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective))) :
    Nonempty (DerivedGluingTheory k) := by
  obtain ⟨i, hi, _⟩ := exists_laurentPigments k
  exact nonempty_derivedGluingTheory_of_exists_laurentArcInputs k ⟨i, hi, h i hi⟩

end LaurentSpecialization

end ArcDiskGluingAssembly

end ExoticS4
