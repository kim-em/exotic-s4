module

public import ExoticS4.Lib.Annular.SimultaneousPolarExterior

/-!
# The moving projection over simultaneous ambient motions

F 385–398. A parameter controls one spatial motion for all the labelled
inputs. The moving fibre is defined by its incidence, embedding, framing,
boundary and germ equations in a fixed weak Whitney ambient space. Applying
the inverse spatial motion to all its lifts gives the inverse
trivialization. Cut boundary faces and the retained physical region stay fixed.
-/

@[expose] public noncomputable section

open Set Function Manifold Metric TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.SimultaneousPolarMotion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Diff" => E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E

universe u
variable {H : Type*} {M B : Type u} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
  {n : ℕ} (a : Fin n → E) {ι : Type*} (source : SourceCollars I M ι)
  (v : Markings n ι) (R K : Set E) [TopologicalSpace B]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (e : P → Diff) (k : C(B, P))
  (w : B → Markings n ι)

local notation "Fibre" => {f : Readings I M n // Prescribed a source v R K f}
local notation "motion" => fun b ↦ e (k b)

/-- The moving tangent lifts satisfy the same intrinsic geometric conditions
at their own labelled centres (F 386–398). -/
def Total := {z : B × Readings I M n //
  Prescribed (motion z.1 ∘ a) source (w z.1) R K z.2}

local notation "Ext" => Total a source R K e k w

instance : TopologicalSpace Ext := inferInstanceAs (TopologicalSpace (Subtype _))

/-- F 391–398. The physical motion and its inverse are smooth parameter families.
It preserves the retained set, the fixed boundary faces and the prescribed collar markings. -/
structure Preserves : Prop where
  forward : ContDiff ℝ ∞ (fun z : P × E ↦ e z.1 z.2)
  backward : ContDiff ℝ ∞ (fun z : P × E ↦ (e z.1).symm z.2)
  region : ∀ b x, motion b x ∈ R ↔ x ∈ R
  bank : ∀ b x, motion b x ∈ K ↔ x ∈ K
  markings : ∀ b, Carries a (motion b) v (w b)

variable (h : Preserves a v R K e k w)

include h in
omit [IsManifold I ∞ M] in
theorem undo {b : B} {f : Readings I M n}
    (hf : Prescribed (motion b ∘ a) source (w b) R K f) :
    Prescribed a source v R K (push (motion b ∘ a) (motion b).symm f) := by
  have eqn : (motion b).symm ∘ (motion b ∘ a) = a := funext fun i ↦ (motion b).symm_apply_apply _
  simpa only [eqn] using hf.push _ source (motion b).symm ((h.markings b).inverse a)
    (fun y ↦ by simpa using (h.region b ((motion b).symm y)).symm)
    (fun y ↦ by simpa using (h.bank b ((motion b).symm y)).symm)

/-- F 391–398. The several-input projection in a smooth ambient-motion
family is a product on the measured Whitney space of collared framed tangles. -/
def product : Ext ≃ₜ B × Fibre := by
  let take (z : Ext) : Fibre := ⟨_, undo a source v R K e k w h z.property⟩
  let put (z : B × Fibre) : Ext := ⟨(z.1,push a (motion z.1) z.2.val),
    z.2.property.push a source _ (h.markings _) (h.region _) (h.bank _)⟩
  have fw := continuous_push (I := I) (M := M) e (fun _ ↦ a) h.forward (fun _ ↦ contDiff_const)
  have bw := continuous_push (I := I) (M := M) (fun p ↦ (e p).symm)
    (fun p ↦ e p ∘ a) h.backward
    (fun i ↦ h.forward.comp (contDiff_id.prodMk (contDiff_const (c := a i))))
  have read : Continuous (fun z : Ext ↦ (k z.val.1,z.val.2)) :=
    ((k.continuous.comp continuous_fst).prodMk continuous_snd).comp continuous_subtypeVal
  have write : Continuous (fun z : B × Fibre ↦ (k z.1,z.2.val)) :=
    (k.continuous.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  refine { toFun := fun z ↦ (z.val.1, take z)
           invFun := put
           left_inv := fun z ↦ Subtype.ext (Prod.ext rfl ?_)
           right_inv := fun z ↦ Prod.ext rfl (Subtype.ext (push_inverse a _ _))
           continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
             ((bw.comp read).subtype_mk _)
           continuous_invFun := (continuous_fst.prodMk (fw.comp write)).subtype_mk _ }
  have eqn : (motion z.val.1).symm ∘ (motion z.val.1 ∘ a) = a :=
    funext fun i ↦ (motion z.val.1).symm_apply_apply _
  simpa only [eqn, Diffeomorph.symm_symm] using
    push_inverse (motion z.val.1 ∘ a) (motion z.val.1).symm z.val.2

/-- Forget the tangle and retain the simultaneous input data. -/
def projection : C(Ext,B) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtypeVal⟩

include h in
/-- F 392–398. Homotopies of the parameter lift for the entire prescribed
strand over a simultaneous smooth ambient-motion chart, with fixed boundary faces. -/
theorem serreFibration_projection :
    TopCat.serreFibrations (_root_.TopCat.ofHom (projection a source R K e k w)) :=
  IsHurewiczFibration.mem_serreFibrations.{0,u} (p := _root_.TopCat.ofHom
    (projection a source R K e k w)) ((isHurewiczFibration_fst Fibre).comp_homeomorph
      (product a source v R K e k w h))

section Quotient

local notation "Y" => ℝ × sphere (0 : E) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩

variable {D L N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace L] [TopologicalSpace N] [ChartedSpace L N]
  {A : ModelWithCorners ℝ D L} [IsManifold A ∞ N]

/-- Compare the normal classes in one lift using a specified change of source.
The same change of source must work in every lift (F 319–324). -/
def AgreesAlong (d : M ≃ₘ⟮I, I⟯ M) (f g : FramedCurveMaps I A M N) : Prop :=
  ∀ x, ∃ he : g.1 (d x) = f.1 x, ∀ j,
    ∃ (hf : (f.2 j x).proj = f.1 x) (hg : (g.2 j (d x)).proj = g.1 (d x)),
      normalClass I f.1 x (f.2 j x) hf =
        normalClass I f.1 x (g.2 j (d x)) (hg.trans he)

omit [IsManifold I ∞ M] in
theorem AgreesAlong.push {d : M ≃ₘ⟮I, I⟯ M} {f g : FramedCurveMaps I A M N}
    (hc : AgreesAlong d f g) (φ : N ≃ₘ⟮A, A⟯ N) :
    AgreesAlong d (MovingPolarExterior.mapCurve φ.toContMDiffMap f)
      (MovingPolarExterior.mapCurve φ.toContMDiffMap g) := by
  intro x
  obtain ⟨he, reps⟩ := hc x
  refine ⟨congrArg φ he, fun j ↦ ?_⟩
  obtain ⟨hf,hg,hn⟩ := reps j
  have eqn := congrArg (curveNormalEquiv (I := I) φ f.1 x) hn
  rw [curveNormalEquiv_normalClass, curveNormalEquiv_normalClass] at eqn
  exact ⟨congrArg φ hf,congrArg φ hg,eqn⟩

/-- Geometric equivalence of simultaneous lifts uses one reparametrization
on the whole strand and compares the normal classes in all its lifts. -/
def Same (f g : Readings I M n) : Prop :=
  ∃ d : M ≃ₘ⟮I, I⟯ M, AgreesAlong d f.1 g.1 ∧ ∀ i, AgreesAlong d (f.2 i) (g.2 i)

omit [IsManifold I ∞ M] in
theorem Same.push {f g : Readings I M n} (hs : Same f g) (φ : Diff) :
    Same (push a φ f) (push a φ g) :=
  let ⟨d,hw,hp⟩ := hs
  ⟨d,hw.push φ,fun i ↦ (hp i).push (polarDiffeomorph φ (a i))⟩

/-- F 319–324. Quotient of the total space of prescribed representatives
by geometric equivalence inside a single moving fibre. -/
def Geometric := Quot (fun z z' : Ext ↦ z.val.1 = z'.val.1 ∧ Same z.val.2 z'.val.2)

local notation "Geo" => Geometric a source R K e k w
local notation "GF" => Quot (fun f g : Fibre ↦ Same f.val g.val)

instance : TopologicalSpace Geo := inferInstanceAs (TopologicalSpace (Quot _))

/-- F 392–398. Taking the geometric quotient preserves this product chart
over a locally compact parameter space. -/
def geometricProduct [LocallyCompactSpace B] : Geo ≃ₜ B × GF := by
  let chart := product a source v R K e k w h
  apply Homeomorph.trans _ (MovingPolarExterior.quotientProduct
    (fun f g : Fibre ↦ Same f.val g.val))
  apply Homeomorph.Quot.congr chart
  intro z z'
  obtain ⟨⟨b,f⟩,hf⟩ := z
  obtain ⟨⟨b',g⟩,hg⟩ := z'
  change (b = b' ∧ Same f g) ↔ b = b' ∧ Same (push _ (motion b).symm f)
    (push _ (motion b').symm g)
  constructor
  · rintro ⟨rfl,hs⟩
    exact ⟨rfl,hs.push _ _⟩
  · rintro ⟨rfl,hs⟩
    have back := hs.push ((motion b).symm ∘ (motion b ∘ a)) (motion b)
    exact ⟨rfl, (push_inverse (motion b ∘ a) (motion b).symm f) ▸
      (push_inverse (motion b ∘ a) (motion b).symm g) ▸ back⟩

/-- Geometric projection to the simultaneous motion parameter. -/
def geometricProjection : C(Geo,B) :=
  ⟨Quot.lift (fun z : Ext ↦ z.val.1) (fun _ _ rel ↦ rel.1),
    continuous_quot_lift _ (continuous_fst.comp continuous_subtypeVal)⟩

include h in
/-- F 392–398. The geometric several-chart projection over this motion
parameter is Serre, including tangles meeting cut boundary faces. -/
theorem serreFibration_geometricProjection [LocallyCompactSpace B] :
    TopCat.serreFibrations (_root_.TopCat.ofHom (geometricProjection a source R K e k w)) := by
  have eqn : (geometricProjection a source R K e k w : Geo → B) =
      Prod.fst ∘ geometricProduct a source v R K e k w h :=
    funext fun z ↦ Quot.inductionOn z (fun _ ↦ rfl)
  apply IsHurewiczFibration.mem_serreFibrations.{0,u}
  change IsHurewiczFibration.{0} (geometricProjection a source R K e k w : Geo → B)
  exact eqn ▸ (isHurewiczFibration_fst GF).comp_homeomorph
    (geometricProduct a source v R K e k w h)

end Quotient

/-- F 381–398. When the spatial motion is supported in a chamber inside
the retained region and disjoint from the cut boundary faces, both set conditions
and the collar compatibility for the transported markings follow. -/
theorem preserves_of_supported (U : Set E) (inside : U ⊆ R) (clear : Disjoint U K)
    (fixed : ∀ b, EqOn (motion b) id Uᶜ)
    (fw : ContDiff ℝ ∞ (fun z : P × E ↦ e z.1 z.2))
    (bw : ContDiff ℝ ∞ (fun z : P × E ↦ (e z.1).symm z.2)) :
    Preserves a v R K e k (fun b ↦ v.move a (motion b)) := by
  have mem_fixed (b : B) (S : Set E) (hs : Disjoint U S) (x : E) :
      motion b x ∈ S ↔ x ∈ S :=
    ⟨fun h ↦ (show x = motion b x from (motion b).injective
      (fixed b (hs.symm.notMem_of_mem_left h)).symm) ▸ h,
     fun h ↦ (fixed b (hs.symm.notMem_of_mem_left h)).symm ▸ h⟩
  exact ⟨fw,bw,fun b x ↦ not_iff_not.mp (mem_fixed b Rᶜ (disjoint_compl_right_iff_subset.mpr
    inside) x),fun b x ↦ mem_fixed b K clear x, fun b ↦ v.carries_move a (motion b)⟩

end ExoticS4.Annular.SimultaneousPolarMotion
