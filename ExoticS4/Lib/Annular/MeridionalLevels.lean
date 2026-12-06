module

public import ExoticS4.Lib.Movie.ParametricCuts
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
public import TauCeti.AlgebraicTopology.Singular.Cech.OrderedQuasiIso
public import TauCeti.Geometry.Manifold.RegularValue.Covering
public import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# The ordered resolution by local meridional levels

For a fixed chart family of compact strands, the admissible levels are
regular for the longitudinal heights and avoid the finite input centers.
Sard gives an admissible level in every nonempty open collar interval.
Joint openness makes the fixed levels into an open cover of the family
(F l.399–404, 421–426).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open CategoryTheory Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

section DiscreteFiber

open SSet
open scoped Simplicial

variable (allowed : Set ℝ)

/-- The ordered simplicial set of allowed levels for a fixed exterior
(F l.399–404, 421–426). -/
def levelNerve : SSet := nerve allowed

/-- Nondegenerate simplices are exactly the strictly increasing lists of
admissible levels (F l.380–384, 421–426). -/
theorem levelNerve_nondegenerate_iff {n : ℕ} (s : (nerve allowed) _⦋n⦌) :
    s ∈ (levelNerve allowed).nonDegenerate n ↔ StrictMono s.obj :=
  PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s

private def clamp (c : allowed) : allowed ⥤ allowed :=
  (show Monotone (fun a : allowed => max c a) from fun _ _ h => max_le_max le_rfl h).functor

private def toClamp (c : allowed) : 𝟭 allowed ⟶ clamp allowed c where
  app a := homOfLE (le_max_right c a)

private def constToClamp (c : allowed) :
    (Functor.const allowed).obj c ⟶ clamp allowed c where
  app a := homOfLE (le_max_left c a)

/-- The discrete allowed-level fiber of the cut resolution is contractible
when it is nonempty. The identity and the constant level both deform to
the same map by replacing any level below the reference by that reference
(F l.399–404, 421–426). -/
theorem levelNerve_contractible (c : allowed) :
    ContractibleSpace |levelNerve allowed| := by
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨SSet.toTopPoint (X := levelNerve allowed) (nerve.objEquiv.symm (nerveEquiv.symm c)), ?_⟩
  have h := (toClamp allowed c).nerveHomotopy.toTop.trans
    (constToClamp allowed c).nerveHomotopy.toTop.symm
  have hi : nerveMap (𝟭 allowed) = 𝟙 (nerve allowed) :=
    nerveFunctor.map_id (Cat.of allowed)
  rw [hi, TauCeti.nerveMap_const, SSet.toTop_map_const,
    CategoryTheory.Functor.map_id] at h
  exact ⟨h⟩

end DiscreteFiber

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι ν : Type} [Finite ι] [Finite ν]

/-- The actual spatial derivative of the longitudinal coordinate of one
strand. Varying the exterior parameter does not contribute a tangent
direction to the cut (F l.381–384, 399–401). -/
def strandDerivative (height : P × ℝ → ℝ) (z : P × ℝ) : ℝ →L[ℝ] ℝ :=
  fderiv ℝ height z ∘L ContinuousLinearMap.inr ℝ P ℝ

/-- The longitudinal derivative uses only the strand parameter, with the
exterior parameter held fixed (F l.381–384). -/
theorem strandDerivative_eq (height : P × ℝ → ℝ) (h : ContDiff ℝ ∞ height)
    (p : P) (t : ℝ) :
    strandDerivative height (p, t) = fderiv ℝ (fun x => height (p, x)) t := by
  exact (((h.differentiable (by simp) (p, t)).hasFDerivAt.comp t
    ((hasFDerivAt_const p t).prodMk (hasFDerivAt_id t))).fderiv).symm

/-- At a transverse strand point, the parameter together with the height is a
joint smooth coordinate. Its local inverse follows the same cut intersection
as the exterior and the cut level vary (F l.380–384, 399–401). -/
theorem isLocalDiffeomorphAt_strandHeight [FiniteDimensional ℝ P]
    (height : P × ℝ → ℝ) (hh : ContDiff ℝ ∞ height) (z : P × ℝ)
    (hreg : Function.Surjective (strandDerivative height z)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P × ℝ) 𝓘(ℝ, P × ℝ) ∞
      (fun w : P × ℝ => (w.1, height w)) z := by
  have hs :
      HasFDerivAt (fun w : P × ℝ => (w.1, height w))
        ((ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ height z)) z :=
    (hasFDerivAt_fst (p := z)).prodMk ((hh.differentiable (by simp) z).hasFDerivAt)
  have hsurj :
      Function.Surjective ((ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ height z)) := by
    rintro ⟨a, b⟩
    obtain ⟨t, ht⟩ := hreg (b - fderiv ℝ height z (a, 0))
    change fderiv ℝ height z (0, t) = _ at ht
    refine ⟨(a, t), Prod.ext rfl ?_⟩
    change fderiv ℝ height z (a, t) = b
    calc
      _ = fderiv ℝ height z ((0, t) + (a, 0)) := by simp
      _ = b := by rw [map_add, ht, sub_add_cancel]
  have hr : IsRegularPoint 𝓘(ℝ, P × ℝ) 𝓘(ℝ, P × ℝ)
      (fun w : P × ℝ => (w.1, height w)) z :=
    isRegularPoint_iff_surjective_fderiv.mpr (hs.fderiv.symm ▸ hsurj)
  exact hr.isLocalDiffeomorphAt rfl (contDiff_fst.prodMk hh).contMDiff (by simp)
    BoundarylessManifold.isInteriorPoint

/-- The open collar levels transverse to the compact strand pieces and off
the infinitesimal input centers (F l.385–401). -/
def goodLevels (J : Set ℝ) (K : ι → Set ℝ) (height : ι → P × ℝ → ℝ)
    (center : ν → P → ℝ) : Set (P × ℝ) :=
  {z | z.2 ∈ J ∧
    (∀ i, ExoticS4.Movie.RegularCutOn (height i) (strandDerivative (height i)) (K i) z.1 z.2) ∧
    ∀ j, center j z.1 ≠ z.2}

/-- Admissibility is open jointly in the exterior parameter and the level
(F l.399–401, 421–422). -/
theorem isOpen_goodLevels {J : Set ℝ} {K : ι → Set ℝ} {height : ι → P × ℝ → ℝ}
    {center : ν → P → ℝ} (hJ : IsOpen J) (hK : ∀ i, IsCompact (K i))
    (hh : ∀ i, ContDiff ℝ ∞ (height i)) (hc : ∀ j, Continuous (center j)) :
    IsOpen (goodLevels J K height center) := by
  have hreg (i : ι) : IsOpen {z : P × ℝ | ExoticS4.Movie.RegularCutOn (height i)
      (strandDerivative (height i)) (K i) z.1 z.2} :=
    ExoticS4.Movie.isOpen_regularCutOn _ _ (hh i).continuous
      (((hh i).continuous_fderiv (by simp)).clm_comp continuous_const) (hK i)
  have hclear (j : ν) : IsOpen {z : P × ℝ | center j z.1 ≠ z.2} :=
    isOpen_ne_fun ((hc j).comp continuous_fst) continuous_snd
  convert (hJ.preimage continuous_snd).inter
    ((isOpen_iInter_of_finite hreg).inter (isOpen_iInter_of_finite hclear)) using 1
  ext ⟨p, t⟩
  simp [goodLevels]

/-- Every exterior in the smooth compact-strand chart has a transverse level in
a nonempty open collar interval, after excluding finitely many centers
(F l.399–401). -/
theorem exists_goodLevel {J : Set ℝ} {K : ι → Set ℝ} {height : ι → P × ℝ → ℝ}
    {center : ν → P → ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) (hK : ∀ i, IsCompact (K i))
    (hh : ∀ i, ContDiff ℝ ∞ (height i)) (p : P) :
    ∃ t, (p, t) ∈ goodLevels J K height center := by
  let reg (i : ι) : Set ℝ := {t | ExoticS4.Movie.RegularCutOn (height i)
    (strandDerivative (height i)) (K i) p t}
  have hop (i : ι) : IsOpen (reg i) :=
    (ExoticS4.Movie.isOpen_regularCutOn _ _ (hh i).continuous
      (((hh i).continuous_fderiv (by simp)).clm_comp continuous_const) (hK i)).preimage
      (continuous_const.prodMk continuous_id)
  have hd (i : ι) : Dense (reg i) := by
    have hslice : ContDiff ℝ ∞ (fun t => height i (p, t)) := (hh i).comp
      (contDiff_const.prodMk contDiff_id)
    have hregular : Dense {t : ℝ | IsRegularValue 𝓘(ℝ) 𝓘(ℝ)
        (fun x => height i (p, x)) t} :=
      hslice.contMDiff.dense_isRegularValue (by simp)
    refine hregular.mono ?_
    intro t ht x _ hx
    rw [strandDerivative_eq _ (hh i)]
    have hp := isRegularValue_iff.mp (Set.mem_ofPred.mp ht) x hx
    exact isRegularPoint_iff_surjective_fderiv.mp hp
  let clear (j : ν) : Set ℝ := {center j p}ᶜ
  have hclear : Dense (⋂ j, clear j) :=
    dense_iInter_of_isOpen (fun j => isOpen_compl_singleton) (fun j => dense_compl_singleton _)
  have hreg : Dense (⋂ i, reg i) := dense_iInter_of_isOpen hop hd
  have hb := hreg.inter_of_isOpen_right hclear
    (isOpen_iInter_of_finite fun j => isOpen_compl_singleton)
  obtain ⟨t, hgood, ht⟩ := hb.exists_mem_open hJ hJne
  exact ⟨t, ht, by simpa [reg] using hgood.1, by simpa [clear, ne_comm] using hgood.2⟩

/-- The fixed level indexed by `t` is valid on this open set of exteriors
(F l.421–426). -/
def fixedLevelOpen {B : TopCat} (G : Set (B × ℝ)) (hG : IsOpen G) (t : ℝ) : Opens B :=
  ⟨{p | (p, t) ∈ G}, hG.preimage (continuous_id.prodMk continuous_const)⟩

/-- Forgetting the levels in the ordered Čech--singular complex of a geometric
family is a quasi-isomorphism when its good levels are jointly open and every
exterior admits one (F l.421–426). This concerns the spaces of choices over
the exteriors. -/
theorem quasiIso_forgetLevels {B : TopCat} {G : Set (B × ℝ)} (hG : IsOpen G)
    (hcover : ∀ p : B, ∃ t : ℝ, (p, t) ∈ G) {k : Type} [CommRing k] :
    QuasiIso (cechTotalAugmentation (fixedLevelOpen G hG) (ModuleCat.of k k)) :=
  quasiIso_cechTotalAugmentation _ _ (eq_univ_of_forall fun p => Set.mem_iUnion.mpr (hcover p))

/-- The chain augmentation forgetting meridional cuts is a quasi-isomorphism
on the smooth compact-strand chart with finite infinitesimal inputs
(F l.399–404, 421–426). -/
theorem quasiIso_forgetGoodLevels {J : Set ℝ} {K : ι → Set ℝ} {height : ι → P × ℝ → ℝ}
    {center : ν → P → ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) (hK : ∀ i, IsCompact (K i))
    (hh : ∀ i, ContDiff ℝ ∞ (height i)) (hc : ∀ j, Continuous (center j))
    {k : Type} [CommRing k] :
    QuasiIso (cechTotalAugmentation
      (fixedLevelOpen (B := TopCat.of P) (goodLevels J K height center)
        (isOpen_goodLevels hJ hK hh hc)) (ModuleCat.of k k)) :=
  quasiIso_forgetLevels (isOpen_goodLevels hJ hK hh hc) (exists_goodLevel hJ hJne hK hh)

end ExoticS4.Annular.MeridionalCut
