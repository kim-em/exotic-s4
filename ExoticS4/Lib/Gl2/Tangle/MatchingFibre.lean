/- Reduced matching Hom and the existing Arc₀ grading (F l.1196–1200, 1206–1211). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingSpanning
public import ExoticS4.Lib.Gl2.GradedFibre

/-! # Homogeneous matching reduction

The homogeneous matching lattice is compared with the existing quantum pieces
of `Arc₀`, retaining the exact degree-four T relation. Under the existing
transcendence hypothesis for the arc basis, `reducedHomEquiv` identifies actual
reduced foam Hom modules with `Arc₀.homDeg`. Its representative formula is the
original Arc₀ reduction. Quantum direct sums and category/dg compatibility
are left to the following increment.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2
open CategoryTheory Equiv
variable {E : Type} [Fintype E] {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

namespace Pigments

/-- Homogeneous squarefree generators exhaust the dot lattice (F l.1196–1197, 1206–1211). -/
theorem dottedSpanDeg_le_gradedHom (π : Perm E) (n : ℕ) :
    P.dottedSpanDeg k π n ≤ P.gradedHom k π n := by
  rw [dottedSpanDeg, Submodule.span_le]
  rintro f ⟨j, S, rfl, rfl⟩
  obtain ⟨f, hf, he⟩ := P.mem_gradedHom.mp (P.dotted_mem_gradedHom (k := k) π S)
  refine P.mem_gradedHom.mpr ⟨f * P.tee ^ j, ?_, ?_⟩
  · simpa only [Nat.mul_comm j 2] using
      P.mul_mem_dotDeg hf (P.pow_mem_dotDeg (P.tee_mem_dotDeg (k := k) (O := E)) j)
  · simpa only [← mul_assoc, he] using mul_comm (P.dotted π S) (P.tee ^ j)

/-- The integral homogeneous lattice has precisely the degree-preserving squarefree span
(F l.1196–1197, 1206–1211). -/
theorem gradedHom_eq_dottedSpanDeg (π : Perm E) (n : ℕ) :
    P.gradedHom k π n = P.dottedSpanDeg k π n :=
  le_antisymm (P.gradedHom_le_dottedSpanDeg π n) (P.dottedSpanDeg_le_gradedHom π n)

end Pigments

namespace Tangle.MatchingModel

/-- Integral homogeneous arc arrows, viewed inside the original arc Hom (F l.1206–1211). -/
def arcHomDegree (a b : Arc P k E) (q : ℤ) : Submodule k (a ⟶ b) :=
  (arcDegree P a b q).comap (P.homSub k (b.perm⁻¹ * a.perm)).subtype

/-- The degree of a monomial `T^j b_S` (F l.1196–1197, 1229–1231). -/
def monomialDegree (a b : Arc P k E)
    (x : ℕ × Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) : ℤ :=
  (Fintype.card E : ℤ) - Arc₀.circles a b + 2 * x.2.card + 4 * x.1

/-- The original homogeneous lattice lies inside the original arc Hom (F l.1206–1211). -/
theorem arcDegree_le_homSub (a b : Arc P k E) (q : ℤ) :
    arcDegree P a b q ≤ P.homSub k (b.perm⁻¹ * a.perm) := by
  refine iSup_le fun n => ?_
  split_ifs
  · exact (P.gradedHom_le_dottedSpanDeg _ _).trans (P.dottedSpanDeg_le_homSub _ _)
  · exact bot_le

/-- The actual homogeneous lattice is the span of exactly the basis monomials of that
quantum degree (F l.1196–1197, 1206–1211). -/
theorem arcDegree_eq_basisSpan (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    arcDegree P a b q =
      (Submodule.span k (Arc₀.homBasis hT a b '' {x | monomialDegree P a b x = q})).map
        (P.homSub k (b.perm⁻¹ * a.perm)).subtype := by
  rw [Submodule.map_span]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    split_ifs with hn
    · rw [P.gradedHom_eq_dottedSpanDeg, Pigments.dottedSpanDeg, Submodule.span_le]
      rintro f ⟨j, S, rfl, rfl⟩
      refine Submodule.subset_span ⟨Arc₀.homBasis hT a b (j, S),
        ⟨(j, S), ?_, rfl⟩, ?_⟩
      · simp only [Set.mem_ofPred_eq, monomialDegree, Arc₀.circles, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat] at hn ⊢
        omega
      · exact P.homBasis_apply hT _ (j, S)
    · exact bot_le
  · rw [Submodule.span_le]
    rintro _ ⟨f, ⟨⟨j, S⟩, hx, rfl⟩, rfl⟩
    change (P.homBasis hT _ (j, S) : ColFun E R) ∈ arcDegree P a b q
    rw [P.homBasis_apply]
    refine Submodule.mem_iSup_of_mem (S.card + 2 * j) ?_
    split_ifs with hq
    · exact P.dottedSpanDeg_le_gradedHom _ _ (Submodule.subset_span ⟨j, S, rfl, rfl⟩)
    · simp only [Set.mem_ofPred_eq, monomialDegree, Arc₀.circles, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat] at hx hq
      omega

/-- The degree submodule inside the original Hom has the corresponding subset of its
existing free basis (F l.1206–1211). -/
theorem arcHomDegree_eq_basisSpan (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    arcHomDegree P a b q =
      Submodule.span k (Arc₀.homBasis hT a b '' {x | monomialDegree P a b x = q}) := by
  rw [arcHomDegree, arcDegree_eq_basisSpan P hT]
  exact Submodule.comap_map_eq_of_injective (Subtype.val_injective) _

/-- Multiplication by T shifts every basis coordinate by one power (F l.1196–1197). -/
theorem coord_teeMul_succ (hT : Transcendental k P.teeVal) (a b : Arc P k E) (j : ℕ)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) (g : a ⟶ b) :
    (Arc₀.homBasis hT a b).coord (j + 1, S) (Arc₀.teeMul a b g) =
      (Arc₀.homBasis hT a b).coord (j, S) g := by
  suffices h : (Arc₀.homBasis hT a b).coord (j + 1, S) ∘ₗ Arc₀.teeMul a b =
      (Arc₀.homBasis hT a b).coord (j, S) from LinearMap.congr_fun h g
  refine (Arc₀.homBasis hT a b).ext fun x => ?_
  classical
  simp [LinearMap.comp_apply, Arc₀.teeMul_homBasis, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, Prod.ext_iff]

/-- Dividing a homogeneous arc arrow by T lowers its actual degree by four; no
inhomogeneous preimage is substituted for a homogeneous relation (F l.1196–1200). -/
theorem teeMul_preimage_degree (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ)
    (g : a ⟶ b) (h : Arc₀.teeMul a b g ∈ arcHomDegree P a b q) :
    g ∈ arcHomDegree P a b (q - 4) := by
  rw [arcHomDegree_eq_basisSpan P hT, (Arc₀.homBasis hT a b).mem_span_image] at h ⊢
  rintro ⟨j, S⟩ hjS
  have hs : (j + 1, S) ∈ ((Arc₀.homBasis hT a b).repr (Arc₀.teeMul a b g)).support := by
    rw [Finsupp.mem_support_iff, ← Module.Basis.coord_apply, coord_teeMul_succ P hT]
    exact Finsupp.mem_support_iff.mp hjS
  have hd := h hs
  simp only [Set.mem_ofPred_eq, monomialDegree, Nat.cast_add, Nat.cast_one] at hd ⊢
  omega

/-- Inclusion of the actual homogeneous lattice into the original arc Hom
(F l.1206–1211). -/
def arcInclusion (a b : Arc P k E) (q : ℤ) : arcDegree P a b q →ₗ[k] (a ⟶ b) :=
  LinearMap.codRestrict (P.homSub k (b.perm⁻¹ * a.perm)) (arcDegree P a b q).subtype
    fun f => arcDegree_le_homSub P a b q f.property

/-- The actual existing Arc₀ reduction, restricted to a homogeneous lattice
(F l.1198–1200). -/
def reducedArcMap (a b : Arc P k E) (q : ℤ) :
    arcDegree P a b q →ₗ[k] ((Arc₀.reduce P k E).obj a ⟶ (Arc₀.reduce P k E).obj b) :=
  (Arc₀.reduceHom a b).comp (arcInclusion P a b q)

/-- Its kernel is the degree-aware T relation, including the homogeneous preimage
condition (F l.1196–1200). -/
theorem reducedArcMap_ker (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    LinearMap.ker (reducedArcMap P a b q) = arcTeeRelation P a b q := by
  ext f
  change (Arc₀.reduce P k E).map (arcInclusion P a b q f) = 0 ↔ f.val ∈ teeArcDegree P a b q
  rw [Arc₀.map_eq_zero_iff, P.mem_teeSub]
  constructor
  · rintro ⟨g, hg, hgf⟩
    refine ⟨g, teeMul_preimage_degree P hT a b q ⟨g, hg⟩ ?_, hgf⟩
    change P.tee * g ∈ arcDegree P a b q
    exact hgf.symm ▸ f.property
  · rintro ⟨g, hg, hgf⟩
    exact ⟨g, arcDegree_le_homSub P a b (q - 4) hg, hgf⟩

/-- Inclusion reaches the full homogeneous submodule of the original Hom (F l.1206–1211). -/
theorem arcInclusion_range (a b : Arc P k E) (q : ℤ) :
    LinearMap.range (arcInclusion P a b q) = arcHomDegree P a b q := by
  rw [arcInclusion, LinearMap.range_codRestrict, Submodule.range_subtype]
  rfl

/-- The image is the graded piece of the already defined total Arc₀ category
(F l.1196–1200, 1206–1211). -/
theorem reducedArcMap_range (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    LinearMap.range (reducedArcMap P a b q) = Arc₀.homDeg hT a b q := by
  rw [reducedArcMap, LinearMap.range_comp, arcInclusion_range, arcHomDegree_eq_basisSpan P hT,
    Submodule.map_span, Arc₀.homDeg_eq_span_image]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, ⟨⟨j, S⟩, hx, rfl⟩, rfl⟩
    cases j with
    | zero => exact Submodule.subset_span ⟨S, by simpa [monomialDegree, Arc₀.degree] using hx, rfl⟩
    | succ j =>
      rw [← Arc₀.teeMul_homBasis hT a b (j, S), Arc₀.reduceHom_teeMul]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    exact Submodule.subset_span ⟨Arc₀.homBasis hT a b (0, S),
      ⟨(0, S), by simpa [monomialDegree, Arc₀.degree] using hS, rfl⟩, rfl⟩

/-- The homogeneous arc quotient is the graded piece of the existing total Arc₀ Hom,
with its original reduction map (F l.1196–1200, 1206–1211). -/
def reducedArcDegreeEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    (arcDegree P a b q ⧸ arcTeeRelation P a b q) ≃ₗ[k] Arc₀.homDeg hT a b q :=
  (Submodule.quotEquivOfEq _ _ (reducedArcMap_ker P hT a b q).symm).trans
    ((reducedArcMap P a b q).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (reducedArcMap_range P hT a b q)))

/-- The quotient comparison evaluates to actual Arc₀ reduction (F l.1198–1200). -/
@[simp] theorem reducedArcDegreeEquiv_mk (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    (q : ℤ) (f : arcDegree P a b q) :
    (reducedArcDegreeEquiv P hT a b q (Submodule.Quotient.mk f)).val = reducedArcMap P a b q f := by
  simp [reducedArcDegreeEquiv]

variable [DecidableEq E]

/-- Actual reduced matching foams identify with the existing Arc₀ quantum piece at
arbitrary source and target shifts (F l.1198–1200, 1206–1211, 1229–1231). -/
def reducedHomEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) (n m : ℤ) :
    ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) ≃ₗ[k]
      Arc₀.homDeg hT a b (m - n) :=
  (reducedMatchingHomEquiv P a b n m).symm.trans (reducedArcDegreeEquiv P hT a b (m - n))

/-- On actual homogeneous representatives the comparison is precisely Arc₀ reduction,
with no choice of a new basis map (F l.1198–1200, 1229–1231). -/
theorem reducedHomEquiv_reduce (hT : Transcendental k P.teeVal) (a b : Arc P k E) (n m : ℤ)
    (f : arcDegree P a b (m - n)) :
    (reducedHomEquiv P hT a b n m ((FoamCat₀.reduce P k E).map
      (X := obj P a n) (Y := obj P b m) (arcToFoam P a b (m - n) f))).val =
        reducedArcMap P a b (m - n) f := by
  rw [← reducedMatchingHomEquiv_mk]
  simp [reducedHomEquiv]

end Tangle.MatchingModel
end ExoticS4.Gl2
