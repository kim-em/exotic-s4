module

public import ExoticS4.Lib.Movie.SpatialSlabs
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# A separating exterior in a prescribed pole comparison

F l.590–601. An exterior-fixed transport of a marked link point preserves
its side of every fixed spatial sphere. Subdivision into shorter transports
preserves the same invariant. For antipodal poles, the two projections of
one latitude circle can lie on opposite sides.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric TauCeti
open scoped Manifold Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- F l.590–601. Any connected trace joining the two sides of a fixed spatial
sphere meets the sphere. The trace may include movie events or use several
time bands. Only continuity of the spatial placement enters. -/
theorem exists_separator_contact {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsPreconnected K) {place : Y → V} (hp : ContinuousOn place K)
    {a b : Y} (ha : a ∈ K) (hb : b ∈ K) {r : ℝ} (hin : ‖place a‖ < r)
    (hout : r < ‖place b‖) : ∃ y ∈ K, place y ∈ sphere (0 : V) r :=
  let ⟨y, hy, he⟩ := hK.intermediate_value ha hb hp.norm ⟨hin.le, hout.le⟩
  ⟨y, hy, mem_sphere_zero_iff_norm.mpr he⟩

/-- F l.590–598. A spatial transport fixing a sphere pointwise keeps each
material point on its original side of that sphere, for the whole motion. -/
theorem SpatialTransport.mem_ball_iff_of_fixed_sphere {a r : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (hC : sphere (0 : V) r ⊆ C) (t : ℝ) (x : V) :
    ‖P.motion t x‖ < r ↔ ‖x‖ < r :=
  let f := fun u => ‖P.motion u x‖
  have hc : Continuous f := (P.smooth.continuous.comp
    (continuous_id.prodMk continuous_const)).norm
  have hbase : f a = ‖x‖ := congrArg norm (P.at_base x)
  have hit {u : ℝ} (hu : f u = r) : x = P.motion u x :=
    (P.motion u).injective (P.fixed u _ (hC (mem_sphere_zero_iff_norm.mpr hu))).symm
  have atHit {s t : ℝ} (hs : f s < r) (ht : r ≤ f t) : False :=
    let ⟨_, hu⟩ := intermediate_value_univ s t hc ⟨hs.le, ht⟩
    have hx : ‖x‖ = r := (congrArg norm (hit hu)).trans hu
    hs.ne ((congrArg norm (P.fixed s x (hC (mem_sphere_zero_iff_norm.mpr hx)))).trans hx)
  ⟨fun ht => lt_of_not_ge fun hx => atHit (s := t) (t := a) ht (hbase.symm ▸ hx),
   fun hx => lt_of_not_ge fun ht => atHit (s := a) (t := t) (hbase.symm ▸ hx) ht⟩

/-- One leg of the material point track required by a framed pole transport.
Each leg can choose its own clock and spatial motion (F l.590–598). -/
def exteriorTransportStep (C : Set V) (x y : V) : Prop :=
  ∃ (a t : ℝ) (P : SpatialTransport V a C), P.motion t x = y

/-- F l.596–601. Even a finite zigzag of reparametrized transports cannot
take a marked point through a sphere kept in the common exterior. -/
theorem side_of_exteriorTransport_chain {r : ℝ} {C : Set V}
    (hC : sphere (0 : V) r ⊆ C) {x y : V}
    (h : Relation.EqvGen (exteriorTransportStep C) x y) : ‖x‖ < r ↔ ‖y‖ < r :=
  Relation.EqvGen.rec (motive := fun x y _ => ‖x‖ < r ↔ ‖y‖ < r)
    (fun _ _ ⟨_, t, P, eq⟩ => eq ▸ (P.mem_ball_iff_of_fixed_sphere hC t _).symm)
    (fun _ => Iff.rfl) (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ hl hr => hl.trans hr) h

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4'" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4') 1
local instance : Fact (Module.finrank ℝ E4' = 3 + 1) := ⟨by simp⟩

private theorem norm_stereographic_latitude (p q : S3) {a : ℝ}
    (h : sphereHeight p q = a) (ha : -1 ≤ a) (hb : a < 1) :
    ‖stereographic' 3 p q‖ = Real.sqrt (4 * (1 + a) / (1 - a)) :=
  let σ := stereographic (norm_eq_of_mem_sphere p)
  have hq : q ∈ σ.source := sublevel_sphereHeight_subset_source p hb h.le
  have hv := (neg_stereographicHeight_eq_iff ha hb (σ q)).mp
    ((sphereHeight_stereographic_symm_apply p (σ q)).symm.trans
      ((congrArg (sphereHeight p) (σ.left_inv hq)).trans h))
  ((OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere p)).repr.norm_map
    (σ q)).trans hv

/-- F l.590–598. For a point on the latitude of height 3/5, the actual
stereographic coordinates from opposite poles have norms four and one. -/
theorem antipodal_latitude_pole_radii (p q : S3) (h : sphereHeight p q = 3 / 5) :
    ‖stereographic' 3 p q‖ = 4 ∧ ‖stereographic' 3 (-p) q‖ = 1 :=
  have hn : sphereHeight (-p) q = -(3 / 5) := (congrFun (sphereHeight_neg p) q).trans
    (congrArg Neg.neg h)
  ⟨(norm_stereographic_latitude p q h (by norm_num) (by norm_num)).trans
      (by norm_num [Real.sqrt_eq_iff_mul_self_eq]),
    (norm_stereographic_latitude (-p) q hn (by norm_num) (by norm_num)).trans (by norm_num)⟩

/-- F l.590–601. Prescribing the two pole readings and fixing the radius-two
separator rules out every exterior-fixed transport chain. The two ends both
miss the separator. -/
theorem no_antipodal_latitude_transport (p q : S3) (h : sphereHeight p q = 3 / 5)
    {C : Set E3} (hC : sphere (0 : E3) 2 ⊆ C) :
    ¬ Relation.EqvGen (exteriorTransportStep C) (stereographic' 3 (-p) q)
      (stereographic' 3 p q) :=
  let ⟨hn, hs⟩ := antipodal_latitude_pole_radii p q h
  fun chain => (by norm_num : ¬ (4 : ℝ) < 2)
    (hn ▸ (side_of_exteriorTransport_chain hC chain).mp (hs.symm ▸ (by norm_num : (1 : ℝ) < 2)))

end ExoticS4.Movie
