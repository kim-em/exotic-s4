import ExoticS4.Paper.Manifold.KnotBarClosedFaceDisks
import ExoticS4.Paper.Manifold.KnotBarSphereComplement

/-!
# Closed face prisms in the actual C7 three-sphere

At X 1489–1496, the unrounded exterior consists of two polar caps joined
by closed face prisms. Here the prisms retain their entire closed disk
factors and meet the caps at their two end disks. The construction uses
the specified sphere embedding and its suspension, with no replacement
of a homeomorphism by a diffeomorphism. Smooth rounding and the embedded
meridian pants remain separate constructions.
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Suspension coordinates in the specified ambient three-sphere
(X 1489–1496). -/
def sphereBand (p : C7Sphere × I) : C7AmbientSphere :=
  euclideanSphereUnreducedSuspensionHomeomorph 2 (UnreducedSuspension.mk _ p)

/-- Continuity of the actual ambient suspension coordinates (X 1489–1496). -/
theorem continuous_sphereBand : Continuous sphereBand :=
  (euclideanSphereUnreducedSuspensionHomeomorph 2).continuous.comp
    (UnreducedSuspension.mk _).continuous

/-- The exact equality relation in suspension coordinates (X 1489–1496). -/
theorem sphereBand_eq_iff (p q : C7Sphere × I) :
    sphereBand p = sphereBand q ↔ p.2 = q.2 ∧ (p.2 ≠ 0 → p.2 ≠ 1 → p.1 = q.1) :=
  (euclideanSphereUnreducedSuspensionHomeomorph 2).injective.eq_iff.trans
    UnreducedSuspension.mk_eq_mk_iff

/-- The interval between the two cap boundaries (X 1489–1496). -/
def facePrismTime (t : I) : I :=
  ⟨(1 + 2 * t.val) / 4, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩

/-- The interval parametrization is continuous (X 1489–1496). -/
theorem continuous_facePrismTime : Continuous facePrismTime :=
  ((continuous_const.add (continuous_const.mul continuous_subtypeVal)).div_const 4).subtype_mk _

/-- The interval parametrization is injective (X 1489–1496). -/
theorem facePrismTime_injective : Function.Injective facePrismTime :=
  fun a b h => Subtype.ext (by linarith
    [show (1 + 2 * a.val) / 4 = (1 + 2 * b.val) / 4 from congrArg Subtype.val h])

/-- No point of a closed face prism is the northern pole (X 1489–1496). -/
theorem facePrismTime_ne_zero (t : I) : facePrismTime t ≠ 0 :=
  fun h => by linarith [show (1 + 2 * t.val) / 4 = 0 from congrArg Subtype.val h, t.property.1]

/-- No point of a closed face prism is the southern pole (X 1489–1496). -/
theorem facePrismTime_ne_one (t : I) : facePrismTime t ≠ 1 :=
  fun h => by linarith [show (1 + 2 * t.val) / 4 = 1 from congrArg Subtype.val h, t.property.2]

/-- A closed face disk times a closed interval, in the actual three-sphere
(X 1489–1496). -/
def facePrismParam {n : ℕ} (v : Vertex n)
    (p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) : C7AmbientSphere :=
  sphereBand (closedFaceDiskParam v p.1, facePrismTime p.2)

/-- Each whole closed prism is continuously parametrized (X 1489–1496). -/
theorem continuous_facePrismParam {n : ℕ} (v : Vertex n) : Continuous (facePrismParam v) :=
  continuous_sphereBand.comp
    (((isClosedEmbedding_closedFaceDiskParam v).continuous.comp continuous_fst).prodMk
      (continuous_facePrismTime.comp continuous_snd))

/-- The closed face prism as a subset, retaining both attaching disks
(X 1489–1496). -/
def facePrism {n : ℕ} (v : Vertex n) : Set C7AmbientSphere := range (facePrismParam v)

/-- Every closed face prism is compact (X 1489–1496). -/
theorem isCompact_facePrism {n : ℕ} (v : Vertex n) : IsCompact (facePrism v) :=
  isCompact_range (continuous_facePrismParam v)

/-- Equality inside the closed prisms retains both disk and interval
coordinates (X 1489–1496). -/
theorem facePrismParam_eq_iff {n : ℕ} (v w : Vertex n)
    (p q : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) :
    facePrismParam v p = facePrismParam w q ↔
      closedFaceDiskParam v p.1 = closedFaceDiskParam w q.1 ∧ p.2 = q.2 :=
  ⟨fun h => ⟨((sphereBand_eq_iff _ _).mp h).2
      (facePrismTime_ne_zero p.2) (facePrismTime_ne_one p.2),
    facePrismTime_injective ((sphereBand_eq_iff _ _).mp h).1⟩,
    fun h => congrArg sphereBand (Prod.ext h.1 (congrArg facePrismTime h.2))⟩

/-- A whole closed face prism is embedded, including both end disks
(X 1489–1496). -/
theorem isClosedEmbedding_facePrismParam {n : ℕ} (v : Vertex n) :
    IsClosedEmbedding (facePrismParam v) :=
  (continuous_facePrismParam v).isClosedEmbedding fun p q h =>
    Prod.ext ((isClosedEmbedding_closedFaceDiskParam v).injective
      ((facePrismParam_eq_iff v v p q).mp h).1) ((facePrismParam_eq_iff v v p q).mp h).2

/-- Distinct face prisms are pairwise disjoint (X 1489–1496). -/
theorem pairwise_disjoint_facePrism (n : ℕ) :
    Pairwise (fun v w : Vertex n => Disjoint (facePrism v) (facePrism w)) :=
  fun v w hvw => Set.disjoint_left.mpr fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    Set.disjoint_left.mp (pairwise_disjoint_sphereClosedFaceDisk n hvw)
      (closedFaceDiskHomeomorph v p.1).property
      (Eq.mp (congrArg (fun z : C7Sphere => z ∈ sphereClosedFaceDisk w)
        ((facePrismParam_eq_iff v w p q).mp (hp.trans hq.symm)).1.symm)
          (closedFaceDiskHomeomorph w q.1).property)

/-- Every point of every prism avoids the actual equatorial graph
(X 1493–1496). -/
theorem facePrismParam_notMem_graph {n : ℕ} (v : Vertex n)
    (p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) :
    facePrismParam v p ∉ Set.range (sphereDualGraphInAmbient n) :=
  fun h => sphereClosedFaceDisk_subset_graphComplement v
    (closedFaceDiskHomeomorph v p.1).property
      ((suspension_mem_ambientGraph_iff n _ _).mp h).2

/-- The last ambient coordinate in suspension coordinates (X 1489–1496). -/
theorem sphereBand_last (p : C7Sphere × I) :
    (sphereBand p).val (Fin.last 3) = 1 - 2 * p.2.val :=
  euclideanSphereUnreducedSuspensionHomeomorph_apply_last 2 p.1 p.2

/-- The northern closed cap (X 1489–1496). -/
def facePrismNorthCap : Set C7AmbientSphere := {x | 1 / 2 ≤ x.val (Fin.last 3)}

/-- The southern closed cap (X 1489–1496). -/
def facePrismSouthCap : Set C7AmbientSphere := {x | x.val (Fin.last 3) ≤ -(1 / 2)}

/-- The northern cap is compact (X 1489–1496). -/
theorem isCompact_facePrismNorthCap : IsCompact facePrismNorthCap :=
  (isClosed_le (f := fun _ : C7AmbientSphere => (1 / 2 : ℝ))
    (g := fun x : C7AmbientSphere => x.val (Fin.last 3)) continuous_const
      ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtypeVal)).isCompact

/-- The southern cap is compact (X 1489–1496). -/
theorem isCompact_facePrismSouthCap : IsCompact facePrismSouthCap :=
  (isClosed_le (f := fun x : C7AmbientSphere => x.val (Fin.last 3))
    (g := fun _ : C7AmbientSphere => -(1 / 2 : ℝ))
      ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtypeVal)
        continuous_const).isCompact

/-- The exact height along every closed face prism (X 1489–1496). -/
theorem facePrismParam_last {n : ℕ} (v : Vertex n)
    (p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) :
    (facePrismParam v p).val (Fin.last 3) = 1 / 2 - p.2.val := by
  simp only [facePrismParam, sphereBand_last, facePrismTime]
  ring

/-- A prism meets the northern cap exactly at its first end disk
(X 1489–1496). -/
theorem facePrismParam_mem_northCap_iff {n : ℕ} (v : Vertex n)
    (p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) :
    facePrismParam v p ∈ facePrismNorthCap ↔ p.2 = 0 :=
  ⟨fun h => Subtype.ext (show p.2.val = (0 : ℝ) from by
    linarith [p.2.property.1, facePrismParam_last v p,
      show (1 / 2 : ℝ) ≤ (facePrismParam v p).val (Fin.last 3) from h]),
    fun h => show (1 / 2 : ℝ) ≤ (facePrismParam v p).val (Fin.last 3) from
      by linarith [facePrismParam_last v p, show p.2.val = (0 : ℝ) from congrArg Subtype.val h]⟩

/-- A prism meets the southern cap exactly at its second end disk
(X 1489–1496). -/
theorem facePrismParam_mem_southCap_iff {n : ℕ} (v : Vertex n)
    (p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) :
    facePrismParam v p ∈ facePrismSouthCap ↔ p.2 = 1 :=
  ⟨fun h => Subtype.ext (show p.2.val = (1 : ℝ) from by
    linarith [p.2.property.2, facePrismParam_last v p,
      show (facePrismParam v p).val (Fin.last 3) ≤ -(1 / 2 : ℝ) from h]),
    fun h => show (facePrismParam v p).val (Fin.last 3) ≤ -(1 / 2 : ℝ) from
      by linarith [facePrismParam_last v p, show p.2.val = (1 : ℝ) from congrArg Subtype.val h]⟩

/-- The intersection with the northern cap is precisely the whole closed
attaching disk, as an equality of sets (X 1489–1496). -/
theorem facePrism_inter_northCap {n : ℕ} (v : Vertex n) :
    facePrism v ∩ facePrismNorthCap = range (fun z => facePrismParam v (z, 0)) :=
  Set.Subset.antisymm
    (fun _ ⟨⟨p, hp⟩, hcap⟩ =>
      let hs := (facePrismParam_mem_northCap_iff v p).mp (hp.symm ▸ hcap)
      ⟨p.1, (congrArg (fun t => facePrismParam v (p.1, t)) hs.symm).trans hp⟩)
    (fun _ ⟨z, hz⟩ => ⟨⟨(z, 0), hz⟩,
      hz ▸ (facePrismParam_mem_northCap_iff v (z, 0)).mpr rfl⟩)

/-- The intersection with the southern cap is precisely the whole closed
attaching disk, as an equality of sets (X 1489–1496). -/
theorem facePrism_inter_southCap {n : ℕ} (v : Vertex n) :
    facePrism v ∩ facePrismSouthCap = range (fun z => facePrismParam v (z, 1)) :=
  Set.Subset.antisymm
    (fun _ ⟨⟨p, hp⟩, hcap⟩ =>
      let hs := (facePrismParam_mem_southCap_iff v p).mp (hp.symm ▸ hcap)
      ⟨p.1, (congrArg (fun t => facePrismParam v (p.1, t)) hs.symm).trans hp⟩)
    (fun _ ⟨z, hz⟩ => ⟨⟨(z, 1), hz⟩,
      hz ▸ (facePrismParam_mem_southCap_iff v (z, 1)).mpr rfl⟩)

/-- The specified graph lies in the equatorial hyperplane (X 1493–1496). -/
theorem sphereDualGraphInAmbient_last (n : ℕ) (x : DualGraph n) :
    (sphereDualGraphInAmbient n x).val (Fin.last 3) = 0 := by
  norm_num [sphereDualGraphInAmbient, sphereEquator,
    euclideanSphereUnreducedSuspensionHomeomorph_apply_last, equatorTime]

/-- The two polar caps are disjoint (X 1489–1496). -/
theorem disjoint_facePrismCaps : Disjoint facePrismNorthCap facePrismSouthCap :=
  Set.disjoint_left.mpr fun x hn hs => by
    linarith [show (1 / 2 : ℝ) ≤ x.val (Fin.last 3) from hn,
      show x.val (Fin.last 3) ≤ -(1 / 2 : ℝ) from hs]

/-- The northern cap avoids the equatorial graph (X 1489–1496). -/
theorem northCap_subset_graphComplement (n : ℕ) :
    facePrismNorthCap ⊆ (range (sphereDualGraphInAmbient n))ᶜ :=
  fun x hx ⟨z, hz⟩ => by
    linarith [show (1 / 2 : ℝ) ≤ x.val (Fin.last 3) from hx,
      sphereDualGraphInAmbient_last n z,
      congrArg (fun y : C7AmbientSphere => y.val (Fin.last 3)) hz]

/-- The southern cap avoids the equatorial graph (X 1489–1496). -/
theorem southCap_subset_graphComplement (n : ℕ) :
    facePrismSouthCap ⊆ (range (sphereDualGraphInAmbient n))ᶜ :=
  fun x hx ⟨z, hz⟩ => by
    linarith [show x.val (Fin.last 3) ≤ -(1 / 2 : ℝ) from hx,
      sphereDualGraphInAmbient_last n z,
      congrArg (fun y : C7AmbientSphere => y.val (Fin.last 3)) hz]

/-- The unrounded compact union of caps and closed face prisms. No smooth
structure or regular-neighbourhood conclusion is inferred from this
definition alone (X 1489–1496). -/
def closedFacePrismUnion (n : ℕ) : Set C7AmbientSphere :=
  facePrismNorthCap ∪ facePrismSouthCap ∪ ⋃ v : Vertex n, facePrism v

/-- The unrounded union is compact (X 1489–1496). -/
theorem isCompact_closedFacePrismUnion (n : ℕ) : IsCompact (closedFacePrismUnion n) :=
  (isCompact_facePrismNorthCap.union isCompact_facePrismSouthCap).union
    (isCompact_iUnion fun v : Vertex n => isCompact_facePrism v)

/-- The entire unrounded compact union lies in the actual open graph
complement (X 1489–1496). -/
theorem closedFacePrismUnion_subset_graphComplement (n : ℕ) :
    closedFacePrismUnion n ⊆ (range (sphereDualGraphInAmbient n))ᶜ :=
  Set.union_subset (Set.union_subset (northCap_subset_graphComplement n)
    (southCap_subset_graphComplement n))
      (Set.iUnion_subset fun v _ ⟨p, hp⟩ => hp ▸ facePrismParam_notMem_graph v p)

/-- The complete suspension interval through a chosen closed face disk
lies in the unrounded compact union (X 1493–1496). -/
theorem sphereBand_mem_closedFacePrismUnion {n : ℕ} (v : Vertex n)
    (x : C7Sphere) (hx : x ∈ sphereClosedFaceDisk v) (t : I) :
    sphereBand (x, t) ∈ closedFacePrismUnion n := by
  by_cases hn : t.val ≤ (1 / 4 : ℝ)
  · exact Or.inl (Or.inl (show (1 / 2 : ℝ) ≤ (sphereBand (x, t)).val (Fin.last 3) from
      by linarith [sphereBand_last (x, t)]))
  · by_cases hs : (3 / 4 : ℝ) ≤ t.val
    · exact Or.inl (Or.inr (show (sphereBand (x, t)).val (Fin.last 3) ≤ -(1 / 2 : ℝ) from
        by linarith [sphereBand_last (x, t)]))
    · let s : I := ⟨2 * t.val - 1 / 2, ⟨by linarith, by linarith⟩⟩
      have ht : facePrismTime s = t := Subtype.ext
        (show (1 + 2 * (2 * t.val - 1 / 2)) / 4 = t.val from by ring)
      exact Or.inr (Set.mem_iUnion.mpr ⟨v,
        ⟨((closedFaceDiskHomeomorph v).symm ⟨x, hx⟩, s), congrArg sphereBand
          (Prod.ext (congrArg (fun y : sphereClosedFaceDisk v => y.val)
            ((closedFaceDiskHomeomorph v).apply_symm_apply ⟨x, hx⟩)) ht)⟩⟩)

/-- The original complete face crossing remains in the compact union,
including the whole nonconstant face-zero reference (X 1493–1496). -/
theorem sphereFacePath_mem_closedFacePrismUnion {n : ℕ} (v : Vertex n) (t : I) :
    sphereFacePath v t ∈ closedFacePrismUnion n :=
  sphereBand_mem_closedFacePrismUnion v (sphereFaceCentre v)
    (sphereFaceCentre_mem_closedDisk v) t

/-- The exact open complement of the unrounded compact union is the
middle band outside every closed face prism (X 1489–1496). -/
theorem compl_closedFacePrismUnion (n : ℕ) :
    (closedFacePrismUnion n)ᶜ = {x : C7AmbientSphere |
      -(1 / 2 : ℝ) < x.val (Fin.last 3) ∧ x.val (Fin.last 3) < 1 / 2 ∧
        ∀ v : Vertex n, x ∉ facePrism v} := by
  ext x
  simp only [closedFacePrismUnion, facePrismNorthCap, facePrismSouthCap, mem_compl_iff,
    mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_le]
  tauto

instance (n : ℕ) : CompactSpace (closedFacePrismUnion n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedFacePrismUnion n)

/-- The actual point inclusion of the compact union into the open graph
complement (X 1493–1496). -/
def closedFacePrismInclusion (n : ℕ) (x : closedFacePrismUnion n) : SphereGraphComplement n :=
  ⟨x.val, closedFacePrismUnion_subset_graphComplement n x.property⟩

/-- The point inclusion is continuous (X 1493–1496). -/
theorem continuous_closedFacePrismInclusion (n : ℕ) : Continuous (closedFacePrismInclusion n) :=
  continuous_subtypeVal.subtype_mk _

/-- The point inclusion is a closed embedding (X 1493–1496). -/
theorem isClosedEmbedding_closedFacePrismInclusion (n : ℕ) :
    IsClosedEmbedding (closedFacePrismInclusion n) :=
  (continuous_closedFacePrismInclusion n).isClosedEmbedding
    fun _ _ h => Subtype.ext (congrArg (fun y : SphereGraphComplement n => y.val) h)

/-- The original northern pole in the compact union (X 1493–1496). -/
def closedFacePrismNorth (n : ℕ) : closedFacePrismUnion n :=
  ⟨sphereNorth n, by simpa using sphereFacePath_mem_closedFacePrismUnion (n := n) (.inl 0) 0⟩

/-- The original southern pole in the compact union (X 1493–1496). -/
def closedFacePrismSouth (n : ℕ) : closedFacePrismUnion n :=
  ⟨sphereSouth n, by simpa using sphereFacePath_mem_closedFacePrismUnion (n := n) (.inl 0) 1⟩

/-- Every original complete face crossing is an actual path in the compact
union, retaining both common endpoints (X 1493–1496). -/
def closedFacePrismFacePath {n : ℕ} (v : Vertex n) :
    Path (closedFacePrismNorth n) (closedFacePrismSouth n) where
  toFun t := ⟨sphereFacePath v t, sphereFacePath_mem_closedFacePrismUnion v t⟩
  continuous_toFun := (sphereFacePath v).continuous.subtype_mk _
  source' := Subtype.ext (sphereFacePath v).source
  target' := Subtype.ext (sphereFacePath v).target

/-- The point inclusion preserves each complete face path pointwise,
including the face-zero reference path (X 1493–1496). -/
theorem closedFacePrismFacePath_map {n : ℕ} (v : Vertex n) :
    (closedFacePrismFacePath v).map (continuous_closedFacePrismInclusion n) =
      graphComplementFacePath v := rfl

end ExoticS4.KnotBar.Pants
