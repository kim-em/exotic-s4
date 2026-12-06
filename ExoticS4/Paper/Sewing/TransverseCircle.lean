module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Circle.Degree

/-! # The balanced transverse winding test

In the circle band of Lemma 6.2 (X l.3237–3242), two transverse
longitudes can have opposite orientations and total degree zero.
Each still has nonzero degree in the transverse circle. A loop
placed in a disk has degree zero under the projection to that circle.
-/

@[expose] public section

namespace ExoticS4.Sewing

open scoped ContinuousMap

/-- A transverse longitude over one fixed point of the original circle
and one fixed height in the circle collar (X l.3237–3242). -/
noncomputable def transverseLongitude (height : ℝ) : C(Circle, Circle × Circle × ℝ) :=
  ⟨fun θ => (1, θ, height), continuous_const.prodMk (continuous_id.prodMk continuous_const)⟩

/-- Projection to the transverse coordinate is a left inverse of this
longitude (X l.3237–3242). -/
theorem transverseLongitude_embedding (height : ℝ) :
    Topology.IsEmbedding (transverseLongitude height) :=
  (show Function.LeftInverse (fun p : Circle × Circle × ℝ => p.2.1)
    (transverseLongitude height) from fun _ => rfl).isEmbedding
      (continuous_fst.comp continuous_snd) (transverseLongitude height).continuous

/-- Distinct heights give disjoint circles even when the two readings
have opposite orientations (X l.3237–3242). -/
theorem transverseLongitude_disjoint {r s : ℝ} (h : r ≠ s) :
    Disjoint (Set.range (transverseLongitude r)) (Set.range (transverseLongitude s)) :=
  Set.disjoint_left.mpr fun _ ⟨_, hu⟩ ⟨_, hv⟩ => h (congrArg (fun p => p.2.2) (hu.trans hv.symm))

/-- Any loop projected through a simply connected transverse chart
has zero degree. In a product disk collar the first circle coordinate
does not enter this projection (X l.3194–3206, 3237–3242). -/
theorem transverse_degree_of_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (p : C(X, Circle)) {x : X} (γ : Path x x) :
    Circle.degree (γ.map p.continuous) = 0 := by
  exact (Circle.degree_eq_of_homotopic
    ((SimplyConnectedSpace.paths_homotopic γ (Path.refl x)).map p)).trans
      (Circle.degree_congr _ (Path.refl (p x)) (fun _ => rfl) |>.trans (Circle.degree_refl _))

/-- The transverse projections of the two oriented longitudes have
opposite degrees. The positive component already obstructs a common
transverse disk chart, despite the vanishing total degree
(X l.3237–3242). -/
theorem transverse_pair_winding :
    Circle.degree Circle.expLoop = 1 ∧ Circle.degree Circle.expLoop.symm = -1 ∧
      Circle.degree Circle.expLoop + Circle.degree Circle.expLoop.symm = 0 := by
  simp [Circle.degree_expLoop, Circle.degree_symm]

/-- The positive component of the balanced pair cannot lift into a
transverse disk, even if the chart moves the basepoint of the loop
(X l.3237–3242). -/
theorem transverse_longitude_no_disk_lift {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] (p : C(X, Circle)) {x : X}
    (γ : Path x x) (h : ∀ t, p (γ t) = Circle.expLoop t) : False :=
  (by decide : (0 : ℤ) ≠ 1)
    ((transverse_degree_of_lift p γ).symm.trans
      ((Circle.degree_congr (γ.map p.continuous) Circle.expLoop h).trans Circle.degree_expLoop))

end ExoticS4.Sewing
