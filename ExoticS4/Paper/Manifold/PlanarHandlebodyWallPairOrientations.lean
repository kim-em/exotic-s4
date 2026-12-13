import ExoticS4.Paper.Manifold.PlanarHandlebodyWallLevelWords
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup

/-! # Orientations of two wall peripheries and a difference cuff

The two inner peripheries of a planar pair of pants have the same angular
orientation. Their product cannot be a difference of two original disk-dual
generators, even up to conjugation and inversion (X 1493–1496).
This obstruction concerns the proposed two-hole construction on one planar
face, not the existence of a different simultaneous C7 cuff construction.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- An integral homomorphism sends every original disk-dual generator to one.
This uses the proved free basis of the actual solid (X 1493–1496). -/
theorem exists_cutTotalExponent (g : ℕ) :
    ∃ q : PathGroup (Solid g) (cutBasepoint g) →* Multiplicative ℤ,
      ∀ i, q (cutDualLoop i) = Multiplicative.ofAdd (1 : ℤ) := by
  obtain ⟨e, he⟩ := exists_cutFreeBasis_dual g
  refine ⟨(FreeGroup.lift (fun _ : Fin g => Multiplicative.ofAdd (1 : ℤ))).comp
    e.symm.toMonoidHom, fun i => ?_⟩
  simp [← he i]

/-- Two equally oriented wall classes and a difference class cannot satisfy
one pants peripheral relation. Arbitrary conjugating paths and inversion of
the difference class are allowed (X 1493–1496). -/
theorem wallPair_no_relation {g : ℕ} (i j k l : Fin g) (b d : Bool)
    (a c z : PathGroup (Solid g) (cutBasepoint g))
    (ha : IsConj a (if b then (cutDualLoop i)⁻¹ else cutDualLoop i))
    (hc : IsConj c (if b then (cutDualLoop j)⁻¹ else cutDualLoop j))
    (hz : IsConj z (if d then (cutDualLoop k * (cutDualLoop l)⁻¹)⁻¹
      else cutDualLoop k * (cutDualLoop l)⁻¹)) :
    a * c * z ≠ 1 := by
  obtain ⟨q, hq⟩ := exists_cutTotalExponent g
  have ha' := isConj_iff_eq.mp (q.map_isConj ha)
  intro h
  have hh := congrArg (fun x => (q x).toAdd) h
  simp only [map_mul, map_one, ha', isConj_iff_eq.mp (q.map_isConj hc),
    isConj_iff_eq.mp (q.map_isConj hz)] at hh
  cases b <;> cases d <;> norm_num [hq] at hh

/-- A pants map whose first two positive peripheries are equally oriented
wall classes cannot have a difference word on its third periphery,
regardless of its basing paths (X 1493–1496). -/
theorem wallPair_no_peripheral_images {g : ℕ} (i j k l : Fin g) (b d : Bool)
    (φ : PathGroup TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.basePt →*
      PathGroup (Solid g) (cutBasepoint g))
    (ha : IsConj (φ (MulOpposite.op TauCeti.ThricePuncturedSphere.periph0))
      (if b then (cutDualLoop i)⁻¹ else cutDualLoop i))
    (hc : IsConj (φ (MulOpposite.op TauCeti.ThricePuncturedSphere.periph1))
      (if b then (cutDualLoop j)⁻¹ else cutDualLoop j)) :
    ¬ IsConj (φ (MulOpposite.op TauCeti.ThricePuncturedSphere.periphInf))
      (if d then (cutDualLoop k * (cutDualLoop l)⁻¹)⁻¹
        else cutDualLoop k * (cutDualLoop l)⁻¹) := by
  intro hz
  apply wallPair_no_relation i j k l b d _ _ _ ha hc hz
  simpa [MulOpposite.op_mul, mul_assoc] using
    congrArg (fun x => φ (MulOpposite.op x))
      TauCeti.ThricePuncturedSphere.periphInf_mul_periph1_mul_periph0

/-- The same obstruction holds at arbitrary transverse wall levels,
using the actual moving basing paths of the whole-circle theorem
(X 1493–1496). -/
theorem wallLevelPair_no_relation {g : ℕ} (i j k l : Fin g) (s t : ℝ) (b d : Bool)
    (a c z : PathGroup (Solid g) (cutBasepoint g))
    (ha : IsConj a (if b then toLoop (Path.Homotopic.Quotient.mk (wallLevelBasedLoop i s))
      else (toLoop (Path.Homotopic.Quotient.mk (wallLevelBasedLoop i s)))⁻¹))
    (hc : IsConj c (if b then toLoop (Path.Homotopic.Quotient.mk (wallLevelBasedLoop j t))
      else (toLoop (Path.Homotopic.Quotient.mk (wallLevelBasedLoop j t)))⁻¹))
    (hz : IsConj z (if d then (cutDualLoop k * (cutDualLoop l)⁻¹)⁻¹
      else cutDualLoop k * (cutDualLoop l)⁻¹)) :
    a * c * z ≠ 1 := by
  exact wallPair_no_relation i j k l b d a c z
    (by simpa only [wallLevelBasedLoop_class, inv_inv] using ha)
    (by simpa only [wallLevelBasedLoop_class, inv_inv] using hc) hz

end ExoticS4.KnotBar.PlanarHandlebody
