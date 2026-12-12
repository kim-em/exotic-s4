module
public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Lasagna.KhovanovVacuum
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
/-!
# Normalized small-input disk movies

A nullary filling already in the unit ball admits a tagged exterior whose
substitution recovers the original filling by an actual ambient isotopy.
The nullary state is the empty-foam unit. The one-input split ball, order,
state map and grading are constructed as well. General normalization and the
one-input exterior/collar insertion remain separate constructions
(MWW l.1045–1076; F l.203–207, 1294–1302).
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie
open Set Filter TauCeti
open scoped Manifold ContDiff Topology

/-- Invert a realized ball motion while retaining all charts and normal germs
(F l.596–601, 1294–1302). -/
theorem RealizesMotion.inverseBall {H : FramedLink → Type} {ℓ : FramedLink}
    {F G : BallFilling H ℓ} {Φ : Diffeotopy (𝓡 4) ∞ E4} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) : RealizesMotion G F Φ.symm e.symm := by
  obtain ⟨⟨K, hK, hfix⟩, htag, hchart, hcarrier, hgerm⟩ := h
  refine ⟨⟨K, hK, fun t y hy =>
    (congrArg (fun z => Φ.symm (t, z)) (hfix t y hy)).symm.trans
      (Φ.symm_apply_apply_mk t y)⟩, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using (htag (e.symm i)).symm
  · refine (hchart (e.symm i)).mono fun y hy => ?_
    simpa only [Equiv.apply_symm_apply, Diffeotopy.final_symm,
      Diffeomorph.symm_apply_apply] using congrArg Φ.final.symm hy.symm
  · rw [Diffeotopy.final_symm, hcarrier, Set.image_image]
    simp only [Diffeomorph.symm_apply_apply, Set.image_id']
  · rw [Diffeotopy.final_symm, hcarrier]
    refine (eventually_nhdsSet_image_symm Φ.final.toHomeomorph hgerm).mono fun x hx => ?_
    change G.surface.f (Φ.final (Φ.final.symm x)) = F.surface.f (Φ.final.symm x) at hx
    simpa only [Diffeomorph.apply_symm_apply] using hx.symm

end ExoticS4.Movie

namespace ExoticS4.Movie.SphericalCobordism
open Gl2.Tangle

/-- A labelled shell substitution gives the exterior presentation
(F l.207–210, 1294–1302). -/
theorem presentsBall_of_labelledSubst {n : ℕ} {src dst : FramedLink}
    (S : SphericalCobordism src dst)
    (inner : BallFilling (fun _ => Option (Fin n)) src)
    (target G : BallFilling (fun _ => Option (Fin n)) dst)
    (hs : (S.labelled (H := fun _ => Option (Fin n)) none).IsSubst S.inputIndex inner G)
    (hi : G.Isotopic target) :
    S.presentsBall inner target := by
  obtain ⟨⟨N, chart, link, label, surface, hb, hd, hf, hc, he⟩,
    one, input, ic, iu⟩ := S
  dsimp only at one input
  subst one
  have hlink : link = fun _ => src := funext fun i =>
    (congrArg link (Subsingleton.elim i ⟨0, by decide⟩)).trans input
  subst hlink
  exact ⟨G, hs, hi⟩

/-- The normalized nullary exterior, with ordered substitution data
(MWW l.1070–1076; F l.1294–1302). -/
theorem exists_nullary_exterior {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 0) (hB : B.IsInUnitBall) :
    ∃ S : SphericalCobordism FramedLink.empty ℓ,
      S.presentsBall (Filling.emptyBall (fun _ => Option (Fin B.n)))
        { B with label := fun i => some i } := by
  let F : BallFilling (fun _ => Option (Fin B.n)) ℓ := { B with label := fun i => some i }
  obtain ⟨G, S, ⟨Φ, e, hm, _⟩, hs⟩ := exists_nullary_shell F hn hB
  exact ⟨S, presentsBall_of_labelledSubst S _ F G
    ((hs none).imp fun _ h => h.2) hm.inverseBall.isotopic⟩
end ExoticS4.Movie.SphericalCobordism

namespace ExoticS4.ClosedDiskMovies
open Gl2.Tangle Movie
open scoped TensorProduct
variable {k : Type} [Field k] (T : FunctorialGl2Theory k)

/-- The split union of no incoming links is the empty link
(MWW l.1045–1076). -/
def nullaryInputs (_links : Fin 0 → FramedLink) : FramedLink := FramedLink.empty

/-- The nullary split ball has no input holes or discarded tags
(MWW l.1045–1076). -/
def nullaryInner (links : Fin 0 → FramedLink) :
    BallFilling (fun _ => Option (Fin 0)) (nullaryInputs links) :=
  Filling.emptyBall _

/-- The empty input enumeration (F l.203–207). -/
def nullaryOrder (links : Fin 0 → FramedLink) : Fin (nullaryInner links).n ≃ Fin 0 :=
  Equiv.refl _

/-- The empty split ball is normalized to the unit ball (MWW l.1045–1048). -/
theorem nullaryInner_unitBall (links : Fin 0 → FramedLink) :
    (nullaryInner links).IsInUnitBall := Filling.emptyBall_isInUnitBall

/-- The nullary split-state comparison is the actual empty-foam unit
(MWW l.1045–1076, F l.1294–1302). -/
def nullaryStates
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (links : Fin 0 → FramedLink) :
    (⨂[k] i, T.linkHomology (links i)) ≃ₗ[k] T.linkHomology FramedLink.empty :=
  (PiTensorProduct.isEmptyEquiv (Fin 0)).trans (T.emptyLinkUnit normalization)

/-- The nullary tensor goes to the empty-foam class, as required by
`ClosedDiskMovies.empty_states` (MWW l.1045–1076). -/
theorem nullaryStates_tprod
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (links : Fin 0 → FramedLink) (x : ∀ i, T.linkHomology (links i)) :
    nullaryStates T normalization links (PiTensorProduct.tprod k x) =
      (T.emptyLinkEquivVacuum normalization).symm T.vacuumClass := by
  simp only [nullaryStates, LinearEquiv.trans_apply,
    PiTensorProduct.isEmptyEquiv_apply_tprod, T.emptyLinkUnit_one]

/-- A single incoming link needs no tensor reordering or sign
(F l.203–207, 1294–1302). -/
def oneInputStates (links : Fin 1 → FramedLink) :
    (⨂[k] i, T.linkHomology (links i)) ≃ₗ[k] T.linkHomology (links 0) :=
  PiTensorProduct.subsingletonEquiv 0

/-- The one-input comparison reads the original label with coefficient +1
(F l.203–207, 1294–1302). -/
theorem oneInputStates_tprod (links : Fin 1 → FramedLink) (x : ∀ i, T.linkHomology (links i)) :
    oneInputStates T links (PiTensorProduct.tprod k x) = x 0 :=
  PiTensorProduct.subsingletonEquiv_apply_tprod 0 x

/-- The literal nullary state required by the disk movie interface
(MWW l.1045–1076). -/
theorem nullary_empty_states
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    HEq (nullaryStates T normalization Fin.elim0 (⨂ₜ[k] i, Fin.elim0 i))
      ((T.emptyLinkEquivVacuum normalization).symm T.vacuumClass) :=
  heq_of_eq (nullaryStates_tprod T normalization Fin.elim0 (fun i => Fin.elim0 i))

/-- The one-input state map adds its sole homological degree
(F l.203–207, 1294–1302). -/
theorem oneInputStates_grade (links : Fin 1 → FramedLink) (degree : Fin 1 → ℤ)
    (x : ∀ i, T.linkHomology (links i)) (hx : ∀ i, x i ∈ T.linkGrade (links i) (degree i)) :
    oneInputStates T links (PiTensorProduct.tprod k x) ∈
      T.linkGrade (links 0) (∑ i, degree i) := by
  simpa only [oneInputStates_tprod, Fin.sum_univ_one] using hx 0

/-- The actual split ball for a single incoming link is its radial shell,
with the original tag (MWW l.1045–1076). -/
def oneInputInner (links : Fin 1 → FramedLink) :
    BallFilling (fun _ => Option (Fin 1)) (links 0) :=
  (SphericalCobordism.radial (links 0)).labelled (some 0)

/-- The one-input split ball lies strictly in the unit ball
(MWW l.1045–1048). -/
theorem oneInputInner_unitBall (links : Fin 1 → FramedLink) :
    (oneInputInner links).IsInUnitBall :=
  (SphericalCobordism.radial (links 0)).inUnitBall

/-- The split ball retains the unique original input tag (F l.203–207). -/
theorem oneInputInner_label (links : Fin 1 → FramedLink) (i : Fin 1) :
    (oneInputInner links).label i = some i :=
  congrArg some (Subsingleton.elim _ _)

/-- The split ball retains the original incoming link (F l.1294–1302). -/
theorem oneInputInner_link (links : Fin 1 → FramedLink) (i : Fin 1) :
    (oneInputInner links).link i = links i :=
  congrArg links (Subsingleton.elim _ _)

/-- The nullary state has the empty sum of homological degrees
(MWW l.1045–1076, F l.203–207). -/
theorem nullaryStates_grade
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (links : Fin 0 → FramedLink) (degree : Fin 0 → ℤ)
    (x : ∀ i, T.linkHomology (links i)) :
    nullaryStates T normalization links (PiTensorProduct.tprod k x) ∈
      T.linkGrade FramedLink.empty (∑ i, degree i) := by
  simpa only [nullaryStates_tprod, Finset.univ_eq_empty, Finset.sum_empty,
    T.emptyLinkUnit_one] using T.emptyLinkUnit_one_mem_grade normalization

/-- The original single input is the split ball's input enumeration
(F l.203–207, 1294–1302). -/
def oneInputOrder (links : Fin 1 → FramedLink) : Fin (oneInputInner links).n ≃ Fin 1 :=
  Equiv.refl _

/-- Choose the actual normalized nullary exterior constructed by puncturing
and moving the original filling (MWW l.1070–1076, F l.1294–1302). -/
def nullaryExterior {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 0) (hB : B.IsInUnitBall) : SphericalCobordism FramedLink.empty ℓ :=
  (SphericalCobordism.exists_nullary_exterior B hn hB).choose

/-- Gluing the empty split ball into the chosen nullary exterior recovers the
original tagged filling up to its actual ambient isotopy
(MWW l.1070–1076, F l.1294–1302). -/
theorem nullaryExterior_presents {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 0) (hB : B.IsInUnitBall) :
    (nullaryExterior B hn hB).presentsBall (Filling.emptyBall (fun _ => Option (Fin B.n)))
      { B with label := fun i => some i } :=
  (SphericalCobordism.exists_nullary_exterior B hn hB).choose_spec

end ExoticS4.ClosedDiskMovies
