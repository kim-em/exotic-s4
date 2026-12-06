module

public import ExoticS4.Lib.ArcGroup.Unipotent.SL2JetCoordinates
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# Finite congruence kernels under an étale homomorphism

A formally étale group homomorphism induces isomorphisms of finite
congruence kernels, compatible with jet truncation. This is the finite-kernel
comparison needed at X Lemma 7.9 (lines 4910–4913).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WithConv Polynomial
open scoped Polynomial

namespace ExoticS4.ArcGroup.Unipotent

section Lifting

variable {k H K T R : Type} [CommRing k] [CommRing H] [CommRing K] [CommRing T] [CommRing R]
  [Algebra k H] [Algebra k K] [Algebra k T] [Algebra k R]

/-- The relative infinitesimal lifting property in terms of compatible base-algebra maps. -/
theorem existsUnique_lift_along_formallyEtale (f : H →ₐ[k] K)
    (hf : f.toRingHom.FormallyEtale) (π : T →ₐ[k] R) (hsurj : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker π.toRingHom))
    (p : H →ₐ[k] T) (q : K →ₐ[k] R) (hq : π.comp p = q.comp f) :
    ∃! g : K →ₐ[k] T, g.comp f = p ∧ π.comp g = q := by
  let := f.toAlgebra
  let := p.toAlgebra
  let := (π.comp p).toAlgebra
  have : IsScalarTower k H K := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have : IsScalarTower k H T := IsScalarTower.of_algebraMap_eq fun c ↦ (p.commutes c).symm
  have : Algebra.FormallyEtale H K := hf
  let π' : T →ₐ[H] R :=
    { toRingHom := π.toRingHom
      commutes' := fun _ ↦ rfl }
  let q' : K →ₐ[H] R :=
    { toRingHom := q.toRingHom
      commutes' := fun x ↦ (AlgHom.congr_fun hq x).symm }
  let g' := Algebra.FormallySmooth.liftOfSurjective q' π' hsurj hnil
  have hg' : π'.comp g' = q' := AlgHom.ext fun x ↦
    Algebra.FormallySmooth.liftOfSurjective_apply q' π' hsurj hnil x
  refine ⟨g'.restrictScalars k, ⟨AlgHom.ext g'.commutes, ?_⟩, fun g hg ↦ ?_⟩
  · exact AlgHom.ext fun x ↦ (AlgHom.congr_fun hg' x : π' (g' x) = q' x)
  · let g₁ : K →ₐ[H] T :=
      { toRingHom := g.toRingHom
        commutes' := AlgHom.congr_fun hg.1 }
    have hh : π'.comp g₁ = q' :=
      AlgHom.ext fun x ↦ (AlgHom.congr_fun hg.2 x : π (g x) = q x)
    have hgg := Algebra.FormallyUnramified.lift_unique' π' hnil g₁ g' (hh.trans hg'.symm)
    exact AlgHom.ext fun x ↦ (AlgHom.congr_fun hgg x : g₁ x = g' x)

end Lifting

section ConstantCoeff

variable (R : Type) [CommRing R] (N : ℕ)

/-- The constant coefficient map of the truncated series algebra splits. -/
theorem truncatedConstantCoeff_surjective : Function.Surjective (truncatedConstantCoeff R N) :=
  fun c ↦ ⟨algebraMap R _ c, (truncatedConstantCoeff R N).commutes c⟩

/-- The ideal of positive-degree coefficients in a truncated series ring is nilpotent. -/
theorem truncatedConstantCoeff_ker_nilpotent :
    IsNilpotent (RingHom.ker (truncatedConstantCoeff R N).toRingHom) := by
  let t := AdjoinRoot.root (X ^ (N + 1) : R[X])
  have hle : RingHom.ker (truncatedConstantCoeff R N).toRingHom ≤ Ideal.span {t} := by
    intro x hx
    let f := truncatedJetCoeffs R N x
    have h₀ : f 0 = 0 := (truncatedJetCoeffs_zero R N x).trans hx
    refine Ideal.mem_span_singleton.mpr ⟨∑ i : Fin N, f i.succ • t ^ (i : ℕ), ?_⟩
    have he : x = truncatedJetSeries R N f := ((truncatedJetCoeffs R N).symm_apply_apply x).symm
    rw [he]
    change (∑ i : Fin (N + 1), f i • t ^ (i : ℕ)) = _
    simp [Fin.sum_univ_succ, h₀, Finset.mul_sum, pow_succ']
  have ht : t ^ (N + 1) = 0 := by
    change AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ (N + 1) = 0
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  refine ⟨N + 1, eq_bot_iff.mpr ((pow_le_pow_left' hle _).trans ?_)⟩
  rw [Ideal.span_singleton_pow, ht, Ideal.span_singleton_zero]

/-- Congruence matrices differ from the identity by a nilpotent matrix, including
over nonreduced test algebras. -/
theorem sl2JetMatrix_isNilpotent_sub_one (g : SL2JetMatrix R N) :
    IsNilpotent (g.val.val - 1) := by
  apply Matrix.isNilpotent_of_forall_apply_mem (truncatedConstantCoeff_ker_nilpotent R N)
  intro i j
  simp [Matrix.sub_apply, sl2JetMatrix_constantCoeff, Matrix.one_apply]

end ConstantCoeff

section Points

variable (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]
  (R : Type) [CommRing R] [Algebra k R] (N : ℕ)

/-- Reduction at zero for the truncated-series model of the jet group. -/
def truncatedKernelReduction :
    WithConv (H →ₐ[k] TruncatedJetRing R N) →* WithConv (H →ₐ[k] R) :=
  AlgHom.mapValue ((truncatedConstantCoeff R N).restrictScalars k)

/-- On algebra maps, reduction at zero is postcomposition with the coefficient map. -/
theorem truncatedKernelReduction_ofConv (p : WithConv (H →ₐ[k] TruncatedJetRing R N)) :
    (truncatedKernelReduction k H R N p).ofConv =
      ((truncatedConstantCoeff R N).restrictScalars k).comp p.ofConv := by
  rw [truncatedKernelReduction, AlgHom.mapValue_apply, ofConv_toConv]

/-- Congruence-kernel points as points on the truncated coefficient ring. -/
abbrev TruncatedKernelPoints := (truncatedKernelReduction k H R N).ker

/-- The points of the scheme-theoretic kernel are the points of the truncated group reducing
to the identity. -/
def jetKernelTruncatedEquiv :
    WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R) ≃* TruncatedKernelPoints k H R N := by
  let e := HopfAlgebra.jetPointsMulEquiv k H R (N + 1)
  let e₀ := firstJetPointsEquiv k H R
  have hone : e₀ (1 : WithConv (HopfAlgebra.jetHopfAlgebra k H 1 →ₐ[k] R)) = 1 :=
    map_one e₀
  have he (f) : truncatedKernelReduction k H R N (e f) =
      e₀ (jetReductionPoints k H R N f) :=
    (firstJetPointsEquiv_reduction k H R N f).symm
  let lift : (jetReductionPoints k H R N).ker ≃* TruncatedKernelPoints k H R N :=
    { toEquiv := Equiv.subtypeEquiv e.toEquiv fun f ↦ by
        change jetReductionPoints k H R N f = 1 ↔ truncatedKernelReduction k H R N (e f) = 1
        rw [he]
        exact ⟨fun hh ↦ (congrArg e₀ hh).trans hone,
          fun hh ↦ e₀.injective (hh.trans hone.symm)⟩
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        change e (x.val * y.val) = e x.val * e y.val
        exact e.map_mul x.val y.val }
  exact (jetKernelPointsEquiv k H R N).trans lift

/-- The truncated-kernel point equivalence uses the actual closed-subgroup inclusion. -/
theorem jetKernelTruncatedEquiv_val (p : WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R)) :
    (jetKernelTruncatedEquiv k H R N p).val =
      HopfAlgebra.jetPointsMulEquiv k H R (N + 1) (jetKernelPointsInclusion k H R N p) := by
  rw [← jetKernelPointsEquiv_val]
  rfl

/-- Truncation of a jet point applies truncation to the coefficient ring. -/
theorem jetKernelTruncatedEquiv_val_truncation
    (p : WithConv (jetKernelHopfAlgebra k H (N + 1) →ₐ[k] R)) :
    (jetKernelTruncatedEquiv k H R N (BialgHom.mapDomain (jetKernelTruncation k H N) p)).val =
      AlgHom.mapValue ((truncatedJetDropLast R N).restrictScalars k)
        (jetKernelTruncatedEquiv k H R (N + 1) p).val := by
  rw [jetKernelTruncatedEquiv_val, jetKernelTruncatedEquiv_val, jetKernelTruncation_points,
    HopfAlgebra.jetPointsMulEquiv_mapDomain_jetTruncation]
  rfl

variable {S : Type} [CommRing S] [Algebra k S]

/-- Naturality of the truncated-series model of congruence points. -/
theorem jetKernelTruncatedEquiv_val_naturality (φ : R →ₐ[k] S)
    (p : WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R)) :
    (jetKernelTruncatedEquiv k H S N (AlgHom.mapValue φ p)).val =
      AlgHom.mapValue (AdjoinRoot.mapAlgHom φ (X ^ (N + 1)) (X ^ (N + 1)) (by simp))
        (jetKernelTruncatedEquiv k H R N p).val := by
  rw [jetKernelTruncatedEquiv_val, jetKernelTruncatedEquiv_val,
    jetKernelPointsInclusion_naturality, HopfAlgebra.jetPointsMulEquiv_naturality]

end Points

section EtaleMaps

variable (k H K : Type) [CommRing k] [CommRing H] [CommRing K] [HopfAlgebra k H]
  [HopfAlgebra k K] (R : Type) [CommRing R] [Algebra k R] (N : ℕ) (f : H →ₐc[k] K)

/-- A group homomorphism sends a point reducing to the identity to one with the same property. -/
def truncatedKernelMap : TruncatedKernelPoints k K R N →* TruncatedKernelPoints k H R N where
  toFun g := ⟨BialgHom.mapDomain f g.val, by
    change truncatedKernelReduction k H R N (BialgHom.mapDomain f g.val) = 1
    have hr : truncatedKernelReduction k K R N g.val = 1 := g.property
    rw [truncatedKernelReduction, ← BialgHom.mapDomain_mapValue_apply,
      ← truncatedKernelReduction, hr, map_one]⟩
  map_one' := Subtype.ext ((BialgHom.mapDomain f).map_one)
  map_mul' g h := Subtype.ext ((BialgHom.mapDomain f).map_mul g.val h.val)

private theorem truncatedKernelMap_ofConv (p : TruncatedKernelPoints k K R N) :
    (truncatedKernelMap k H K R N f p).val.ofConv = p.val.ofConv.comp f.toAlgHom := by
  change (BialgHom.mapDomain f p.val).ofConv = _
  rw [BialgHom.mapDomain_apply, ofConv_toConv]

private theorem truncatedKernel_point_reduction (g : TruncatedKernelPoints k K R N) :
    ((truncatedConstantCoeff R N).restrictScalars k).comp g.val.ofConv =
      (1 : WithConv (K →ₐ[k] R)).ofConv :=
  (truncatedKernelReduction_ofConv k K R N g.val).symm.trans (congrArg ofConv g.property)

private theorem truncatedKernel_existsUnique_lift (hf : f.toAlgHom.toRingHom.FormallyEtale)
    (p : TruncatedKernelPoints k H R N) :
    ∃! g : K →ₐ[k] TruncatedJetRing R N, g.comp f.toAlgHom = p.val.ofConv ∧
      ((truncatedConstantCoeff R N).restrictScalars k).comp g =
        (1 : WithConv (K →ₐ[k] R)).ofConv := by
  let π := (truncatedConstantCoeff R N).restrictScalars k
  have hp := truncatedKernel_point_reduction k H R N p
  have hc : (1 : WithConv (H →ₐ[k] R)).ofConv =
      (1 : WithConv (K →ₐ[k] R)).ofConv.comp f.toAlgHom := by
    have he := congrArg ofConv ((BialgHom.mapDomain (A := R) f).map_one)
    rw [BialgHom.mapDomain_apply, ofConv_toConv] at he
    exact he.symm
  exact existsUnique_lift_along_formallyEtale f.toAlgHom hf π
    (truncatedConstantCoeff_surjective R N) (truncatedConstantCoeff_ker_nilpotent R N)
    p.val.ofConv (1 : WithConv (K →ₐ[k] R)).ofConv (hp.trans hc)

/-- Formal étaleness makes the congruence-kernel point map bijective. -/
theorem truncatedKernelMap_bijective (hf : f.toAlgHom.toRingHom.FormallyEtale) :
    Function.Bijective (truncatedKernelMap k H K R N f) := by
  constructor
  · intro x y h
    let p := truncatedKernelMap k H K R N f x
    obtain ⟨g, _, hunique⟩ := truncatedKernel_existsUnique_lift k H K R N f hf p
    apply Subtype.ext
    apply ofConv_injective
    have hx : x.val.ofConv.comp f.toAlgHom = p.val.ofConv :=
      (truncatedKernelMap_ofConv k H K R N f x).symm
    have hy : y.val.ofConv.comp f.toAlgHom = p.val.ofConv :=
      (truncatedKernelMap_ofConv k H K R N f y).symm.trans (congrArg (fun a ↦ a.val.ofConv) h.symm)
    exact (hunique _ ⟨hx, truncatedKernel_point_reduction k K R N x⟩).trans
      (hunique _ ⟨hy, truncatedKernel_point_reduction k K R N y⟩).symm
  · intro p
    obtain ⟨g, hg, -⟩ := truncatedKernel_existsUnique_lift k H K R N f hf p
    have hker : toConv g ∈ TruncatedKernelPoints k K R N := by
      change truncatedKernelReduction k K R N (toConv g) = 1
      apply ofConv_injective
      rw [truncatedKernelReduction_ofConv, ofConv_toConv, hg.2]
    refine ⟨⟨toConv g, hker⟩, Subtype.ext (ofConv_injective ?_)⟩
    rw [truncatedKernelMap_ofConv, ofConv_toConv, hg.1]

/-- A formally étale homomorphism induces an isomorphism on finite congruence points. -/
def etaleJetKernelPointsEquiv (hf : f.toAlgHom.toRingHom.FormallyEtale) :
    WithConv (jetKernelHopfAlgebra k K N →ₐ[k] R) ≃*
      WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R) :=
  (jetKernelTruncatedEquiv k K R N).trans <|
    (MulEquiv.ofBijective (truncatedKernelMap k H K R N f)
      (truncatedKernelMap_bijective k H K R N f hf)).trans
        (jetKernelTruncatedEquiv k H R N).symm

/-- The point comparison is induced by the original homomorphism on truncated-series points. -/
theorem jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val
    (hf : f.toAlgHom.toRingHom.FormallyEtale)
    (x : WithConv (jetKernelHopfAlgebra k K N →ₐ[k] R)) :
    (jetKernelTruncatedEquiv k H R N (etaleJetKernelPointsEquiv k H K R N f hf x)).val =
      BialgHom.mapDomain f (jetKernelTruncatedEquiv k K R N x).val := by
  simp only [etaleJetKernelPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

variable {S : Type} [CommRing S] [Algebra k S]

/-- Naturality of the formally étale comparison on finite congruence kernels. -/
theorem etaleJetKernelPointsEquiv_naturality (hf : f.toAlgHom.toRingHom.FormallyEtale)
    (φ : R →ₐ[k] S) (x : WithConv (jetKernelHopfAlgebra k K N →ₐ[k] R)) :
    etaleJetKernelPointsEquiv k H K S N f hf (AlgHom.mapValue φ x) =
      AlgHom.mapValue φ (etaleJetKernelPointsEquiv k H K R N f hf x) := by
  apply (jetKernelTruncatedEquiv k H S N).injective
  apply Subtype.ext
  rw [jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val,
    jetKernelTruncatedEquiv_val_naturality, jetKernelTruncatedEquiv_val_naturality,
    jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val,
    BialgHom.mapDomain_mapValue_apply]

/-- The étale comparison commutes with the genuine finite jet transition maps. -/
theorem etaleJetKernelPointsEquiv_truncation (hf : f.toAlgHom.toRingHom.FormallyEtale)
    (x : WithConv (jetKernelHopfAlgebra k K (N + 1) →ₐ[k] R)) :
    etaleJetKernelPointsEquiv k H K R N f hf
      (BialgHom.mapDomain (jetKernelTruncation k K N) x) =
      BialgHom.mapDomain (jetKernelTruncation k H N)
        (etaleJetKernelPointsEquiv k H K R (N + 1) f hf x) := by
  apply (jetKernelTruncatedEquiv k H R N).injective
  apply Subtype.ext
  rw [jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val,
    jetKernelTruncatedEquiv_val_truncation, jetKernelTruncatedEquiv_val_truncation,
    jetKernelTruncatedEquiv_etaleJetKernelPointsEquiv_val,
    BialgHom.mapDomain_mapValue_apply]

/-- The formally étale point comparison is an isomorphism of group-valued functors. -/
def etaleJetKernelPointsIso (hf : f.toAlgHom.toRingHom.FormallyEtale) :
    HopfAlgebra.pointsFunctor (R := k) (H := jetKernelHopfAlgebra k K N) ≅
      HopfAlgebra.pointsFunctor (R := k) (H := jetKernelHopfAlgebra k H N) :=
  NatIso.ofComponents (fun A ↦ (etaleJetKernelPointsEquiv k H K A N f hf).toGrpIso) (by
    intro X Y φ
    ext x
    exact etaleJetKernelPointsEquiv_naturality k H K X N f hf φ.hom x)

/-- A formally étale homomorphism induces a Hopf algebra isomorphism on congruence kernels. -/
def etaleJetKernelEquiv (hf : f.toAlgHom.toRingHom.FormallyEtale) :
    jetKernelHopfAlgebra k H N ≃ₐc[k] jetKernelHopfAlgebra k K N :=
  _root_.CommHopfAlgCat.ofIso
    (((CommHopfAlgCat.pointsFunctor (R := k)).preimageIso
      (X := Opposite.op (_root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k K N)))
      (Y := Opposite.op (_root_.CommHopfAlgCat.of k (jetKernelHopfAlgebra k H N)))
      (etaleJetKernelPointsIso k H K N f hf)).unop)

end EtaleMaps

end ExoticS4.ArcGroup.Unipotent
