import ExoticS4.Paper.Manifold.SatelliteAnnulusCollar
import ExoticS4.Paper.Manifold.SatelliteAnnulusCorner

/-!
# An endpoint neighborhood in the compact satellite bar

Use signed radial distance on the pants side and the outward half-tube coordinate on the
satellite side. The two real coordinates describe the physical corner at each end of the
outer annulus of X (2.6), l.861–867.
-/

open TauCeti Set Topology CategoryTheory Limits
open scoped unitInterval NNReal ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint

private abbrev S := ↥(Icc (-(1/4) : ℝ) (1/4))
private abbrev T := ↥(Icc (-(1/4) : ℝ) (5/4))
private abbrev Ambient := Circle × S × T

/-- A closed block containing both endpoint corners. Negative radial coordinates
occur precisely over the longitude interval of the pants. -/
def Block := {q : Ambient // 0 ≤ (q.2.1 : ℝ) ∨ (q.2.2 : ℝ) ∈ Icc 0 1}
deriving TopologicalSpace

instance : CompactSpace Block :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact <|
    (isClosed_le continuous_const (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))).union
      (isClosed_Icc.preimage (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))))

/-- Meridian phase in the physical block. -/
def angle (x : Block) : Circle := x.val.1
/-- The tube coordinate is positive on the exterior and negative on the pants side. -/
def normal (x : Block) : ℝ := x.val.2.1
/-- Longitude parameter, extended past both ends of the attached annulus. -/
def height (x : Block) : ℝ := x.val.2.2

private theorem eq_of_coords {x y : Block}
    (hθ : angle x = angle y) (hs : normal x = normal y) (ht : height x = height y) : x = y :=
  Subtype.ext (Prod.ext hθ (Prod.ext (Subtype.ext hs) (Subtype.ext ht)))

private theorem angle_cont : Continuous angle := continuous_fst.comp continuous_subtypeVal
private theorem normal_cont : Continuous normal := by unfold normal; fun_prop
private theorem height_cont : Continuous height := by unfold height; fun_prop

private def radius (x : Block) : ℝ := 2 + min 0 (normal x)
private theorem radius_bounds (x : Block) : 7/4 ≤ radius x ∧ radius x ≤ 2 := by
  have h := x.val.2.1.property.1
  change -(1/4) ≤ normal x at h
  unfold radius
  constructor
  · have := le_min (by norm_num : -(1/4:ℝ) ≤ 0) h
    linarith
  · linarith [min_le_left (0:ℝ) (normal x)]

/-- The point on the radial pants segment. On the nonpositive side its radius is two plus the signed normal. -/
def pantsPoint (x : Block) : Pants :=
  ⟨(radius x : ℂ) * (angle x : ℂ), by
    have hr := radius_bounds x
    have hn : ‖(radius x : ℂ) * (angle x : ℂ)‖ = radius x := by
      simp [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ radius x)]
    have hd := norm_sub_norm_le ((radius x : ℂ) * (angle x : ℂ)) 1
    change 1/4 ≤ _ ∧ 1/4 ≤ _ ∧ _ ≤ 2
    rw [hn]
    rw [hn,norm_one] at hd
    exact ⟨by linarith, by linarith,hr.2⟩⟩

private theorem pantsPoint_cont : Continuous pantsPoint := by
  have h : Continuous radius := by unfold radius; fun_prop (disch := assumption) [normal]
  exact (Complex.continuous_ofReal.comp h |>.mul (continuous_subtypeVal.comp angle_cont)).subtype_mk _

variable (p : ℕ) (hp : Odd p)

private def pantsMap (x : Block) : Bar p hp :=
  fromPants p hp (pantsPoint x, projIcc 0 1 zero_le_one (height x))

private def exteriorMap (x : Block) : Bar p hp :=
  fromExterior p hp (knotBoundaryCollar p hp
    ((angle x, Circle.exp (height x - 1/2)), (normal x).toNNReal))

private theorem pantsMap_cont : Continuous (pantsMap p hp) :=
  (fromPants p hp).hom.continuous.comp (pantsPoint_cont.prodMk (by unfold height; fun_prop))

private theorem exteriorMap_cont : Continuous (exteriorMap p hp) := by
  apply (fromExterior p hp).hom.continuous.comp
  apply (knotBoundaryCollar p hp).continuous.comp
  exact (angle_cont.prodMk (Circle.exp.continuous.comp (height_cont.sub continuous_const))).prodMk
    (by unfold normal; fun_prop)

private theorem maps_agree {x : Block} (hs : normal x = 0) (ht : height x ∈ Icc 0 1) :
    pantsMap p hp x = exteriorMap p hp x := by
  apply (pants_eq_fromCollar_iff p hp _ _ _).mpr
  use (angle x, ⟨height x,ht⟩)
  rw [projIcc_of_mem _ ht]
  refine ⟨Prod.ext (Subtype.ext ?_) rfl,rfl,?_⟩
  · change 2 * (angle x : ℂ) = (radius x : ℂ) * _
    simp [radius, hs]
  · simp [hs]

/-- The two physical embeddings paste on the meridional strip; this map includes
the parts of the exterior on both sides of the strip's endpoint longitudes. -/
def toBar (x : Block) : Bar p hp :=
  if 0 ≤ normal x then exteriorMap p hp x else pantsMap p hp x

private theorem on_pants {x : Block} (hs : normal x ≤ 0) (ht : height x ∈ Icc 0 1) :
    toBar p hp x = pantsMap p hp x := by
  unfold toBar
  split_ifs with h
  · exact (maps_agree p hp (le_antisymm hs h) ht).symm
  · rfl

theorem toBar_continuous : Continuous (toBar p hp) := by
  let A := {x : Block | 0 ≤ normal x}
  let B := {x : Block | normal x ≤ 0 ∧ height x ∈ Icc 0 1}
  have hA : IsClosed A := isClosed_le continuous_const normal_cont
  have hB : IsClosed B := (isClosed_le normal_cont continuous_const).inter
    (isClosed_Icc.preimage height_cont)
  have covers : A ∪ B = univ := eq_univ_of_forall fun x ↦ by
    by_cases h : 0 ≤ normal x
    · exact Or.inl h
    · exact Or.inr ⟨le_of_not_ge h,x.property.resolve_left h⟩
  apply continuousOn_univ.mp
  rw [← covers]
  apply ContinuousOn.union_of_isClosed _ _ hA hB
  · exact (exteriorMap_cont p hp).continuousOn.congr fun x hx ↦ by simp [toBar, show 0 ≤ normal x from hx]
  · exact (pantsMap_cont p hp).continuousOn.congr fun x hx ↦ on_pants p hp hx.1 hx.2

private theorem arg_longitude (x : Block) :
    Complex.arg (Circle.exp (height x - 1/2) : ℂ) = height x - 1/2 := by
  apply Circle.arg_exp
  all_goals have hx := x.val.2.2.property; change -(1/4) ≤ height x ∧ height x ≤ 5/4 at hx
  all_goals linarith [Real.pi_gt_three]

private theorem exterior_coords {x y : Block} (hx : 0 ≤ normal x) (hy : 0 ≤ normal y)
    (e : exteriorMap p hp x = exteriorMap p hp y) : x = y := by
  have h := (knotBoundaryCollar_isOpenEmbedding p hp).injective ((fromExterior_closed p hp).injective e)
  have ht := congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ Complex.arg (z.1.2 : ℂ)) h
  have hs := congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ (z.2 : ℝ)) h
  change Complex.arg (Circle.exp (height x - 1/2) : ℂ) = Complex.arg (Circle.exp (height y - 1/2) : ℂ) at ht
  change ((normal x).toNNReal : ℝ) = ((normal y).toNNReal : ℝ) at hs
  rw [arg_longitude, arg_longitude] at ht
  rw [Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy] at hs
  exact eq_of_coords (congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ z.1.1) h) hs (by linarith)

/-- Restriction to the physical half-tube in the satellite exterior. -/
theorem toBar_exterior (x : Block) (hs : 0 ≤ normal x) :
    toBar p hp x = fromExterior p hp (knotBoundaryCollar p hp
      ((angle x, Circle.exp (height x - 1/2)), ⟨normal x,hs⟩)) := by
  simp only [toBar,hs,ite_true,exteriorMap]
  exact congrArg (fromExterior p hp) (congrArg (knotBoundaryCollar p hp)
    (Prod.ext rfl (NNReal.eq (Real.coe_toNNReal _ hs))))

/-- Restriction to the native radial pants at the given longitude height. -/
theorem toBar_pants (x : Block) (hs : normal x ≤ 0) (ht : height x ∈ Icc 0 1) :
    toBar p hp x = fromPants p hp (pantsPoint x,⟨height x,ht⟩) := by
  rw [on_pants p hp hs ht]
  unfold pantsMap
  rw [projIcc_of_mem _ ht]

theorem pantsPoint_eq_of_nonpos (x : Block) (hs : normal x ≤ 0) :
    (pantsPoint x : ℂ) = ((2 + normal x : ℝ) : ℂ) * (angle x : ℂ) := by
  change (radius x : ℂ) * _ = _
  rw [radius,min_eq_right hs]

private theorem norm_pantsPoint (x : Block) : ‖(pantsPoint x : ℂ)‖ = radius x := by
  have hr := (radius_bounds x).1
  change ‖(radius x : ℂ) * (angle x : ℂ)‖ = _
  simp [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ radius x)]

private theorem pants_coords {x y : Block} (hx : normal x < 0) (hy : normal y < 0)
    (e : pantsMap p hp x = pantsMap p hp y) : x = y := by
  have h := (fromPants_closed p hp).injective e
  have hn := congrArg (fun z : Pants × I ↦ ‖(z.1 : ℂ)‖) h
  change ‖(pantsPoint x : ℂ)‖ = ‖(pantsPoint y : ℂ)‖ at hn
  rw [norm_pantsPoint,norm_pantsPoint] at hn
  have hs : normal x = normal y := by
    simpa [radius,min_eq_right hx.le,min_eq_right hy.le] using hn
  have ht := congrArg (fun z : Pants × I ↦ (z.2 : ℝ)) h
  change (projIcc 0 1 zero_le_one (height x) : ℝ) = (projIcc 0 1 zero_le_one (height y) : ℝ) at ht
  rw [projIcc_of_mem _ (show height x ∈ Icc 0 1 from x.property.resolve_left (not_le.mpr hx)),
    projIcc_of_mem _ (show height y ∈ Icc 0 1 from y.property.resolve_left (not_le.mpr hy))] at ht
  apply eq_of_coords _ hs ht
  have he := congrArg (fun z : Pants × I ↦ (z.1 : ℂ)) h
  change (radius x : ℂ) * (angle x : ℂ) = (radius y : ℂ) * (angle y : ℂ) at he
  rw [← hn] at he
  have hr := (radius_bounds x).1
  exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith : radius x ≠ 0)) he)

private theorem pants_ne_exterior {x y : Block} (hx : normal x < 0) :
    pantsMap p hp x ≠ exteriorMap p hp y := by
  intro he
  obtain ⟨u,hu,-⟩ := (pants_eq_fromCollar_iff p hp _ _ _).mp he
  have h := congrArg (fun z : Pants × I ↦ ‖(z.1 : ℂ)‖) hu
  change ‖2 * (u.1 : ℂ)‖ = ‖(pantsPoint x : ℂ)‖ at h
  rw [norm_pantsPoint] at h
  simp [radius,min_eq_right hx.le] at h
  linarith

/-- The model is embedded in the compact bar, including the two seam circles. -/
theorem toBar_isClosedEmbedding : IsClosedEmbedding (toBar p hp) := by
  apply (toBar_continuous p hp).isClosedEmbedding
  intro x y he
  by_cases hx : 0 ≤ normal x <;> by_cases hy : 0 ≤ normal y <;> simp only [toBar,hx,hy,ite_true,ite_false] at he
  · exact exterior_coords p hp hx hy he
  · exact (pants_ne_exterior p hp (lt_of_not_ge hy) he.symm).elim
  · exact (pants_ne_exterior p hp (lt_of_not_ge hx) he).elim
  · exact pants_coords p hp (lt_of_not_ge hx) (lt_of_not_ge hy) he

private def pantsOpen : Set (Pants × I) := {q | 7/4 < ‖(q.1 : ℂ)‖}

private def longitudeOpen : Set Circle := Circle.exp '' Ioo (-(3/4) : ℝ) (3/4)

private def tubeOpen : Set ((Circle × Circle) × ℝ≥0) :=
  {x | x.1.2 ∈ longitudeOpen ∧ (x.2 : ℝ) < 1/4}

private theorem pantsOpen_isOpen : IsOpen pantsOpen :=
  isOpen_lt continuous_const ((continuous_subtypeVal.comp continuous_fst).norm)

private theorem tubeOpen_isOpen : IsOpen tubeOpen :=
  (((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo).preimage
    (continuous_snd.comp continuous_fst))).inter
      (isOpen_lt (NNReal.continuous_coe.comp continuous_snd) continuous_const)

/-- An open subspace of the physical bar whose closure fits inside the compact block.
The two excluded sets are the closed polar cuts in the native parts. -/
def patch : Set (Bar p hp) :=
  ((fromPants p hp) '' pantsOpenᶜ ∪
    (fromExterior p hp) '' ((knotBoundaryCollar p hp) '' tubeOpen)ᶜ)ᶜ

theorem isOpen_patch : IsOpen (patch p hp) :=
  (((fromPants_closed p hp).isClosedMap _ pantsOpen_isOpen.isClosed_compl).union
    ((fromExterior_closed p hp).isClosedMap _
      ((knotBoundaryCollar_isOpenEmbedding p hp).isOpenMap _ tubeOpen_isOpen).isClosed_compl)).isOpen_compl

private theorem outerLongitude_mem (t : I) : longitudeArc t ∈ longitudeOpen :=
  ⟨t.val-1/2,⟨by linarith [t.property.1],by linarith [t.property.2]⟩,rfl⟩

/-- Both endpoint meridian circles belong to the patch, as does every intermediate circle. -/
theorem attachment_mem_patch (q : Circle × I) :
    fromPants p hp (pantsAnnulus q) ∈ patch p hp := by
  rintro (⟨x,hx,he⟩ | ⟨y,hy,he⟩)
  · apply hx
    rw [(fromPants_closed p hp).injective he]
    change 7/4 < ‖2 * (q.1 : ℂ)‖
    norm_num
  · have eq : fromExterior p hp (meridionalAnnulus p hp q) = fromPants p hp (pantsAnnulus q) :=
      ((bar_identify_iff p hp _ _).mpr ⟨q,rfl,rfl⟩).symm
    apply hy
    rw [(fromExterior_closed p hp).injective (he.trans eq.symm)]
    exact ⟨((q.1,longitudeArc q.2),0),⟨outerLongitude_mem _,by norm_num⟩,knotBoundaryCollar_zero p hp _⟩

private theorem pantsOpen_mem_range {x : Pants × I} (hx : x ∈ pantsOpen) :
    fromPants p hp x ∈ range (toBar p hp) := by
  let z : ℂ := x.1
  change 7/4 < ‖z‖ at hx
  have hn : ‖z‖ ≠ 0 := by linarith
  have hComplex : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  let θ : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hn])⟩
  have hz : (‖z‖ : ℂ) * (θ : ℂ) = z := by dsimp [θ]; field_simp
  have hub : ‖z‖ ≤ 2 := x.1.property.2.2
  let b : Block := ⟨(θ, ⟨‖z‖-2,⟨by linarith,by linarith⟩⟩,⟨(x.2 : ℝ),⟨by linarith [x.2.property.1],by linarith [x.2.property.2]⟩⟩), Or.inr x.2.property⟩
  have hs : normal b ≤ 0 := sub_nonpos.mpr hub
  have hr : radius b = ‖z‖ := by rw [radius,min_eq_right hs]; change 2+(‖z‖-2) = _; ring
  refine ⟨b,(on_pants p hp hs x.2.property).trans ?_⟩
  apply congrArg (fromPants p hp)
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (radius b : ℂ) * (θ : ℂ) = z
    rwa [hr]
  · exact projIcc_val zero_le_one x.2

private theorem tubeOpen_mem_range {x : (Circle × Circle) × ℝ≥0} (hx : x ∈ tubeOpen) :
    fromExterior p hp (knotBoundaryCollar p hp x) ∈ range (toBar p hp) := by
  obtain ⟨v,hv,he⟩ := hx.1
  let b : Block := ⟨(x.1.1,⟨(x.2 : ℝ),⟨by linarith [x.2.property],hx.2.le⟩⟩,
    ⟨v+1/2,⟨by linarith [hv.1],by linarith [hv.2]⟩⟩), Or.inl x.2.property⟩
  have hs : 0 ≤ normal b := x.2.property
  refine ⟨b,?_⟩
  simp only [toBar, hs,ite_true,exteriorMap]
  apply congrArg (fromExterior p hp)
  apply congrArg (knotBoundaryCollar p hp)
  refine Prod.ext (Prod.ext rfl ?_) (NNReal.eq (Real.coe_toNNReal _ hs))
  change Circle.exp (v + 1/2 - 1/2) = _
  simpa using he

theorem patch_subset_range : patch p hp ⊆ range (toBar p hp) := by
  intro y hy
  have hc := TauCeti.TopCat.range_union_range_of_isPushout (IsPushout.of_hasPushout
    (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp)))
  rcases hc.symm ▸ (mem_univ y) with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · apply pantsOpen_mem_range p hp
    by_contra hn
    exact hy (Or.inl ⟨x,hn,rfl⟩)
  · have hx : x ∈ (knotBoundaryCollar p hp) '' tubeOpen := by
      by_contra hn
      exact hy (Or.inr ⟨x,hn,rfl⟩)
    obtain ⟨u,hu,rfl⟩ := hx
    exact tubeOpen_mem_range p hp hu

/-- The strict radial and longitude bounds in the physical annulus neighborhood. -/
def patchCoordinates : Set Block :=
  {x | normal x ∈ Ioo (-(1/4) : ℝ) (1/4) ∧ height x ∈ Ioo (-(1/4) : ℝ) (5/4)}

private theorem longitude_mem_longitudeOpen_iff (x : Block) :
    Circle.exp (height x - 1/2) ∈ longitudeOpen ↔ height x ∈ Ioo (-(1/4) : ℝ) (5/4) := by
  constructor
  · rintro ⟨v,hv,he⟩
    have harg := congrArg (fun q : Circle ↦ Complex.arg (q : ℂ)) he
    rw [arg_longitude, Circle.arg_exp (by linarith [hv.1, Real.pi_gt_three])
      (by linarith [hv.2, Real.pi_gt_three])] at harg
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · intro hx
    exact ⟨height x - 1/2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩

/-- The physical open patch is exactly the part of the closed block with strict cut bounds. -/
theorem toBar_mem_patch_iff (x : Block) : toBar p hp x ∈ patch p hp ↔ x ∈ patchCoordinates := by
  by_cases hs : 0 ≤ normal x
  · let q : (Circle × Circle) × ℝ≥0 := ((angle x, Circle.exp (height x - 1/2)), ⟨normal x,hs⟩)
    rw [toBar_exterior p hp x hs]
    have hq : q ∈ tubeOpen ↔ x ∈ patchCoordinates := by
      change (_ ∧ normal x < 1 / 4) ↔ _
      rw [longitude_mem_longitudeOpen_iff]
      exact ⟨fun h ↦ ⟨⟨by linarith, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
    change fromExterior p hp (knotBoundaryCollar p hp q) ∈ patch p hp ↔ _
    rw [← hq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hn
      apply h
      exact Or.inr ⟨_, fun ⟨z,hz,he⟩ ↦ hn
        ((knotBoundaryCollar_isOpenEmbedding p hp).injective he ▸ hz), rfl⟩
    · rintro (⟨y,hy,he⟩ | ⟨y,hy,he⟩)
      · obtain ⟨u,rfl,-⟩ := (pants_eq_fromCollar_iff p hp y q.1 q.2).mp he
        apply hy
        change 7 / 4 < ‖2 * (u.1 : ℂ)‖
        norm_num
      · exact hy ⟨q,h,(fromExterior_closed p hp).injective he.symm⟩
  · have hs' : normal x < 0 := lt_of_not_ge hs
    have ht : height x ∈ Icc 0 1 := x.property.resolve_left hs
    let y : Pants × I := (pantsPoint x, ⟨height x,ht⟩)
    have hry : ‖(y.1 : ℂ)‖ = 2 + normal x := by
      change ‖(pantsPoint x : ℂ)‖ = _
      rw [norm_pantsPoint, radius, min_eq_right hs'.le]
    have hy : y ∈ pantsOpen ↔ x ∈ patchCoordinates := by
      change 7 / 4 < ‖(y.1 : ℂ)‖ ↔ _
      rw [hry]
      exact ⟨fun h ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
        fun h ↦ by linarith [h.1.1]⟩
    rw [toBar_pants p hp x hs'.le ht, ← hy]
    change fromPants p hp y ∈ patch p hp ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hn
      exact h (Or.inl ⟨y,hn,rfl⟩)
    · rintro (⟨z,hz,e⟩ | ⟨z,-,e⟩)
      · exact hz (((fromPants_closed p hp).injective e).symm ▸ h)
      · obtain ⟨u,hu,-⟩ := (bar_identify_iff p hp y z).mp e.symm
        have hnorm : ‖(y.1 : ℂ)‖ = 2 := by rw [← hu]; change ‖2 * (u.1 : ℂ)‖ = 2; norm_num
        linarith

/-- Signed coordinates on the entire physical open annulus neighborhood. -/
def patchHomeomorph : ↥patchCoordinates ≃ₜ ↥(patch p hp) :=
  ((toBar_isClosedEmbedding p hp).isEmbedding.homeomorphImage patchCoordinates).trans
    (Homeomorph.setCongr (by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (toBar_mem_patch_iff p hp x).mpr hx
      · intro hy
        obtain ⟨x,rfl⟩ := patch_subset_range p hp hy
        exact ⟨x,(toBar_mem_patch_iff p hp x).mp hy,rfl⟩))

@[simp] theorem patchHomeomorph_apply (x : ↥patchCoordinates) :
    (patchHomeomorph p hp x).val = toBar p hp x.val := rfl

private def interpolatedHeight (q : I × ↥patchCoordinates) : ℝ :=
  (1 - (q.1 : ℝ)) * height q.2.val +
    (q.1 : ℝ) * (projIcc 0 1 zero_le_one (height q.2.val) : ℝ)

private theorem interpolatedHeight_inside (q : I × ↥patchCoordinates) :
    interpolatedHeight q ∈ Ioo (-(1/4) : ℝ) (5/4) := by
  have h := (projIcc 0 1 zero_le_one (height q.2.val)).property
  exact (convex_Ioo (-(1/4) : ℝ) (5/4)) q.2.property.2
    ⟨by linarith [h.1], by linarith [h.2]⟩ (sub_nonneg.mpr q.1.property.2)
    q.1.property.1 (sub_add_cancel _ _)

private theorem interpolatedHeight_fixed {q : I × ↥patchCoordinates}
    (h : height q.2.val ∈ Icc 0 1) : interpolatedHeight q = height q.2.val := by
  rw [interpolatedHeight, projIcc_of_mem _ h]
  change (1 - (q.1 : ℝ)) * height q.2.val + (q.1 : ℝ) * height q.2.val = height q.2.val
  ring

private theorem interpolatedNormal_inside (q : I × ↥patchCoordinates) :
    (1 - (q.1 : ℝ)) * normal q.2.val ∈ Ioo (-(1/4) : ℝ) (1/4) := by
  have h := (convex_Ioo (-(1/4) : ℝ) (1/4)) q.2.property.1
    (show (0 : ℝ) ∈ Ioo (-(1/4) : ℝ) (1/4) by norm_num) (sub_nonneg.mpr q.1.property.2)
    q.1.property.1 (sub_add_cancel _ _)
  simpa only [smul_eq_mul, mul_zero, add_zero] using h

/-- During the deformation the signed normal moves to zero and the height moves to its
projection into the attaching longitude interval. -/
def patchTrack : C(I × ↥patchCoordinates, ↥patchCoordinates) := by
  let newNormal (q : I × ↥patchCoordinates) := (1 - (q.1 : ℝ)) * normal q.2.val
  have hf (q : I × ↥patchCoordinates) : 0 ≤ newNormal q ∨ interpolatedHeight q ∈ Icc 0 1 := by
    rcases q.2.val.property with hn | hh
    · exact Or.inl (mul_nonneg (sub_nonneg.mpr q.1.property.2) hn)
    · exact Or.inr (interpolatedHeight_fixed hh ▸ hh)
  refine ⟨fun q ↦ ⟨⟨(angle q.2.val, ⟨newNormal q, ⟨(interpolatedNormal_inside q).1.le,
      (interpolatedNormal_inside q).2.le⟩⟩, ⟨interpolatedHeight q, ⟨(interpolatedHeight_inside q).1.le,
      (interpolatedHeight_inside q).2.le⟩⟩), hf q⟩,
      interpolatedNormal_inside q, interpolatedHeight_inside q⟩, ?_⟩
  repeat' apply Continuous.subtype_mk
  refine (angle_cont.comp (continuous_subtypeVal.comp continuous_snd)).prodMk ?_
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    unfold newNormal normal
    fun_prop
  · apply Continuous.subtype_mk
    unfold interpolatedHeight height
    fun_prop

theorem patchTrack_zero (x : ↥patchCoordinates) : patchTrack (0, x) = x := by
  apply Subtype.ext
  exact eq_of_coords rfl (by change (1 - 0) * normal x.val = _; ring)
    (by change interpolatedHeight (0, x) = _; simp [interpolatedHeight])

theorem patchTrack_normal (t : I) (x : ↥patchCoordinates) :
    normal (patchTrack (t, x)).val = (1 - (t : ℝ)) * normal x.val := rfl

theorem patchTrack_height_fixed (t : I) (x : ↥patchCoordinates) (h : height x.val ∈ Icc 0 1) :
    height (patchTrack (t, x)).val = height x.val :=
  interpolatedHeight_fixed h

theorem patchTrack_one_normal (x : ↥patchCoordinates) : normal (patchTrack (1, x)).val = 0 := by
  simp [patchTrack_normal]

theorem patchTrack_one_height (x : ↥patchCoordinates) :
    height (patchTrack (1, x)).val ∈ Icc 0 1 := by
  change interpolatedHeight (1, x) ∈ _
  simp [interpolatedHeight]

theorem patchTrack_fixed (t : I) (x : ↥patchCoordinates) (hn : normal x.val = 0)
    (hh : height x.val ∈ Icc 0 1) : patchTrack (t, x) = x := by
  apply Subtype.ext
  exact eq_of_coords rfl (by simp [patchTrack_normal, hn]) (patchTrack_height_fixed t x hh)

/-- In the block the exterior piece is exactly the side with nonnegative normal. -/
theorem toBar_mem_exterior_iff (x : Block) :
    toBar p hp x ∈ range (fromExterior p hp) ↔ 0 ≤ normal x := by
  constructor
  · intro hx
    by_contra hn
    have hs : normal x < 0 := lt_of_not_ge hn
    have ht : height x ∈ Icc 0 1 := x.property.resolve_left hn
    obtain ⟨z,hz⟩ := hx
    rw [toBar_pants p hp x hs.le ht] at hz
    obtain ⟨u,hu,-⟩ := (bar_identify_iff p hp _ _).mp hz.symm
    have h : ‖(pantsPoint x : ℂ)‖ = 2 := by
      have he : (pantsAnnulus u).1 = pantsPoint x := congrArg Prod.fst hu
      rw [← he]
      change ‖2 * (u.1 : ℂ)‖ = 2
      norm_num
    rw [norm_pantsPoint, radius, min_eq_right hs.le] at h
    linarith
  · intro hs
    rw [toBar_exterior p hp x hs]
    exact mem_range_self _

/-- In the block the pants piece is exactly the nonpositive side over the attaching heights. -/
theorem toBar_mem_pants_iff (x : Block) :
    toBar p hp x ∈ range (fromPants p hp) ↔ normal x ≤ 0 ∧ height x ∈ Icc 0 1 := by
  constructor
  · intro hx
    by_cases hn : 0 ≤ normal x
    · obtain ⟨y,hy⟩ := hx
      rw [toBar_exterior p hp x hn] at hy
      obtain ⟨u,-,hu,hs⟩ := (pants_eq_fromCollar_iff p hp _ _ _).mp hy
      have hs' : normal x = 0 := congrArg NNReal.toReal hs
      have ha := congrArg (fun w : Circle × Circle ↦ Complex.arg (w.2 : ℂ)) hu
      change Complex.arg (Circle.exp ((u.2 : ℝ) - 1 / 2) : ℂ) =
        Complex.arg (Circle.exp (height x - 1 / 2) : ℂ) at ha
      rw [arg_longitude, Circle.arg_exp (by linarith [u.2.property.1, Real.pi_gt_three])
        (by linarith [u.2.property.2, Real.pi_gt_three])] at ha
      exact ⟨hs'.le, ⟨by linarith [u.2.property.1], by linarith [u.2.property.2]⟩⟩
    · exact ⟨le_of_not_ge hn, x.property.resolve_left hn⟩
  · rintro ⟨hs,ht⟩
    rw [toBar_pants p hp x hs ht]
    exact mem_range_self _

private def attachingCoordinates : C(Circle × I, ↥patchCoordinates) := by
  let a (q : Circle × I) : Block :=
    ⟨(q.1, ⟨0, by norm_num⟩, ⟨q.2.val, ⟨by linarith [q.2.property.1], by linarith [q.2.property.2]⟩⟩),
      Or.inl le_rfl⟩
  refine ⟨fun q ↦ ⟨a q, ?_⟩, ?_⟩
  · change (0 : ℝ) ∈ Ioo (-(1/4)) (1/4) ∧ (q.2 : ℝ) ∈ Ioo (-(1/4)) (5/4)
    exact ⟨by norm_num, ⟨by linarith [q.2.property.1], by linarith [q.2.property.2]⟩⟩
  unfold a
  repeat' apply Continuous.subtype_mk
  exact continuous_fst.prodMk (continuous_const.prodMk
    ((continuous_subtypeVal.comp continuous_snd).subtype_mk _))

/-- The marked attaching annulus as a subspace of its actual open neighborhood. -/
def patchAttaching : C(Circle × I, ↥(patch p hp)) :=
  (patchHomeomorph p hp).toContinuousMap.comp attachingCoordinates

@[simp] theorem patchAttaching_apply (q : Circle × I) :
    (patchAttaching p hp q).val = fromPants p hp (pantsAnnulus q) := by
  change toBar p hp (attachingCoordinates q).val = _
  rw [toBar_pants p hp (attachingCoordinates q).val (show (0 : ℝ) ≤ 0 from le_rfl) q.2.property]
  apply congrArg (fromPants p hp)
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [pantsPoint_eq_of_nonpos (attachingCoordinates q).val (show (0 : ℝ) ≤ 0 from le_rfl)]
  change ((2 + 0 : ℝ) : ℂ) * (q.1 : ℂ) = 2 * (q.1 : ℂ)
  norm_num

private def projectCoordinates : C(↥patchCoordinates, Circle × I) :=
  ⟨fun x ↦ (angle x.val, projIcc 0 1 zero_le_one (height x.val)),
    (angle_cont.comp continuous_subtypeVal).prodMk
      (continuous_projIcc.comp (height_cont.comp continuous_subtypeVal))⟩

private theorem projectCoordinates_attachingCoordinates (q : Circle × I) :
    projectCoordinates (attachingCoordinates q) = q :=
  Prod.ext rfl (projIcc_val zero_le_one q.2)

private theorem patchTrack_one (x : ↥patchCoordinates) :
    patchTrack (1, x) = attachingCoordinates (projectCoordinates x) := by
  apply Subtype.ext
  exact eq_of_coords rfl (patchTrack_one_normal x)
    (by
      change interpolatedHeight (1, x) = (projIcc 0 1 zero_le_one (height x.val) : ℝ)
      simp [interpolatedHeight])

private def physicalPatchTrack : C(I × ↥(patch p hp), ↥(patch p hp)) :=
  (patchHomeomorph p hp).toContinuousMap.comp
    (patchTrack.comp ((Homeomorph.refl I).prodCongr (patchHomeomorph p hp).symm).toContinuousMap)

/-- The physical annulus patch retracts onto the entire actual attaching annulus.
This homotopy fixes the marked annulus at every time. -/
def patchRetraction :
    (ContinuousMap.id ↥(patch p hp)).HomotopyRel
      ((patchAttaching p hp).comp (projectCoordinates.comp (patchHomeomorph p hp).symm.toContinuousMap))
      (range (patchAttaching p hp)) where
  toContinuousMap := physicalPatchTrack p hp
  map_zero_left x := by
    change patchHomeomorph p hp (patchTrack (0, (patchHomeomorph p hp).symm x)) = x
    rw [patchTrack_zero, Homeomorph.apply_symm_apply]
  map_one_left x := congrArg (patchHomeomorph p hp) (patchTrack_one _)
  prop' t := by
    rintro _ ⟨q,rfl⟩
    change patchHomeomorph p hp (patchTrack
      (t, (patchHomeomorph p hp).symm (patchHomeomorph p hp (attachingCoordinates q)))) = _
    rw [Homeomorph.symm_apply_apply, patchTrack_fixed t (attachingCoordinates q) rfl q.2.property]
    rfl

/-- The physical annulus patch has the homotopy type of the parametrized attaching annulus. -/
def patchAttachingHomotopyEquiv : ContinuousMap.HomotopyEquiv (Circle × I) ↥(patch p hp) where
  toFun := patchAttaching p hp
  invFun := projectCoordinates.comp (patchHomeomorph p hp).symm.toContinuousMap
  left_inv := by
    have h : (projectCoordinates.comp (patchHomeomorph p hp).symm.toContinuousMap).comp
        (patchAttaching p hp) = ContinuousMap.id (Circle × I) := by
      ext q : 1
      change projectCoordinates ((patchHomeomorph p hp).symm
        (patchHomeomorph p hp (attachingCoordinates q))) = q
      rw [Homeomorph.symm_apply_apply, projectCoordinates_attachingCoordinates]
    rw [h]
  right_inv := ⟨(patchRetraction p hp).toHomotopy.symm⟩

/-- Restrict an embedding to the inverse image of an open subset contained in its range. -/
def restrictEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    (f : X → Y) (hf : IsEmbedding f) (V : Set Y) (hV : IsOpen V) (hs : V ⊆ range f) :
    OpenPartialHomeomorph X Y where
  toFun := f
  invFun := Function.invFun f
  source := f ⁻¹' V
  target := V
  map_source' _ hx := hx
  map_target' y hy := by change f (Function.invFun f y) ∈ V; rwa [Function.invFun_eq (hs hy)]
  left_inv' x _ := Function.leftInverse_invFun hf.injective x
  right_inv' _ hy := Function.invFun_eq (hs hy)
  open_source := hV.preimage hf.continuous
  open_target := hV
  continuousOn_toFun := hf.continuous.continuousOn
  continuousOn_invFun := hf.isInducing.continuousOn_iff.mpr <|
    continuous_id.continuousOn.congr fun y hy ↦ Function.invFun_eq (hs hy)

private def reflect (upper : Bool) (t : ℝ) : ℝ := if upper then 1-t else t

private theorem reflect_twice (upper : Bool) (t : ℝ) : reflect upper (reflect upper t) = t := by
  cases upper <;> simp [reflect]

private theorem reflect_cont (upper : Bool) : Continuous (reflect upper) := by
  cases upper <;> unfold reflect <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop

private def diagonal (upper : Bool) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (x.1 - reflect upper x.2, x.1 + reflect upper x.2)
  invFun z := ((z.1+z.2)/2, reflect upper ((z.2-z.1)/2))
  left_inv x := by
    refine Prod.ext (by dsimp; ring) ?_
    dsimp
    rw [show (x.1 + reflect upper x.2 - (x.1 - reflect upper x.2))/2 = reflect upper x.2 by ring]
    exact reflect_twice _ _
  right_inv z := by dsimp; rw [reflect_twice]; exact Prod.ext (by ring) (by ring)
  continuous_toFun := (continuous_fst.sub ((reflect_cont _).comp continuous_snd)).prodMk
    (continuous_fst.add ((reflect_cont _).comp continuous_snd))
  continuous_invFun := (by exact (show Continuous (fun z : ℝ × ℝ ↦ (z.1+z.2)/2) by fun_prop).prodMk ((reflect_cont upper).comp (by fun_prop)))

/-- Change from signed physical normal coordinates to the flattened endpoint plane. -/
def plane (upper : Bool) := (diagonal upper).trans AnnulusCorner.chart

private theorem plane_nonneg (upper : Bool) (x : ℝ × ℝ) :
    0 ≤ (plane upper x).2 ↔ 0 ≤ x.1 ∨ 0 ≤ reflect upper x.2 :=
  AnnulusCorner.flat_nonneg_iff _ _

/-- Keeping the meridian circle and flattening the transverse endpoint sector
gives the model of a boundary chart. -/
abbrev Model := Circle × ℝ × ℝ≥0

private def modelMap (upper : Bool) (x : Block) : Model :=
  (angle x,(plane upper (normal x,height x)).1,⟨(plane upper (normal x,height x)).2,by
    apply (plane_nonneg _ _).mpr
    rcases x.property with hs | ht
    · exact Or.inl hs
    · right
      cases upper <;> simp [reflect,height] <;> linarith [ht.1,ht.2]⟩)

private theorem modelMap_embedding (upper : Bool) : IsEmbedding (modelMap upper) := by
  have hc : Continuous (fun x : Block ↦ plane upper (normal x,height x)) :=
    (plane upper).continuous.comp (normal_cont.prodMk height_cont)
  have he : Continuous (modelMap upper) :=
    angle_cont.prodMk ((continuous_fst.comp hc).prodMk ((continuous_snd.comp hc).nonnegMk _))
  apply (he.isClosedEmbedding ?_).isEmbedding
  intro x y heq
  have e := congrArg (fun q : Model ↦ (q.2.1,(q.2.2 : ℝ))) heq
  have h := (plane upper).injective (show plane upper (normal x,height x) = plane upper (normal y,height y) from e)
  exact eq_of_coords (congrArg (fun z : Model ↦ z.1) heq) (congrArg Prod.fst h) (congrArg Prod.snd h)

private def signed (upper : Bool) (q : Model) : ℝ × ℝ :=
  (plane upper).symm (q.2.1, (q.2.2 : ℝ))

private def modelPatch (upper : Bool) : Set Model :=
  {q | |(signed upper q).1| < 1/4 ∧ |reflect upper (signed upper q).2| < 1/4}

private theorem modelPatch_open (upper : Bool) : IsOpen (modelPatch upper) := by
  have hs : Continuous (signed upper) := (plane upper).symm.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk (NNReal.continuous_coe.comp (continuous_snd.comp continuous_snd)))
  exact (isOpen_lt (continuous_fst.comp hs).abs continuous_const).inter
    (isOpen_lt ((reflect_cont upper).comp (continuous_snd.comp hs)).abs continuous_const)

private theorem modelPatch_subset_range (upper : Bool) : modelPatch upper ⊆ range (modelMap upper) := by
  intro q hq
  let z := signed upper q
  have hplane : plane upper z = (q.2.1,(q.2.2 : ℝ)) := (plane upper).apply_symm_apply _
  have hs : -(1/4) < z.1 ∧ z.1 < 1/4 := abs_lt.mp hq.1
  have ht : -(1/4) < reflect upper z.2 ∧ reflect upper z.2 < 1/4 := abs_lt.mp hq.2
  have hn := (plane_nonneg upper z).mp (by rw [hplane]; exact q.2.2.property)
  have hheight : z.2 ∈ Icc (-(1/4)) (5/4) := by
    cases upper <;> simp [reflect] at ht <;> constructor <;> linarith [ht.1,ht.2]
  have hcorner : 0 ≤ z.1 ∨ z.2 ∈ Icc 0 1 := hn.imp_right fun h ↦ by
    cases upper <;> simp [reflect] at ht h <;> constructor <;> linarith [ht.1,ht.2]
  let b : Block := ⟨(q.1,⟨z.1,hs.1.le,hs.2.le⟩,⟨z.2,hheight⟩),hcorner⟩
  have h₁ : (plane upper z).1 = q.2.1 := congrArg Prod.fst hplane
  have h₂ : (plane upper z).2 = (q.2.2 : ℝ) := congrArg Prod.snd hplane
  exact ⟨b,Prod.ext rfl (Prod.ext h₁ (NNReal.eq h₂))⟩

/-- Height of the lower or upper end of the compact longitude strip. -/
def endpointHeight (upper : Bool) : I := if upper then 1 else 0

private def center (upper : Bool) (θ : Circle) : Block :=
  ⟨(θ,⟨0,by constructor <;> norm_num⟩,⟨(endpointHeight upper : ℝ),by
    have := (endpointHeight upper).property
    constructor <;> linarith [this.1,this.2]⟩), Or.inl le_rfl⟩

private instance : Nonempty Block := ⟨center false 1⟩

private theorem center_toBar (upper : Bool) (θ : Circle) :
    toBar p hp (center upper θ) = fromPants p hp (pantsAnnulus (θ,endpointHeight upper)) := by
  rw [on_pants p hp (show normal (center upper θ) ≤ 0 from le_rfl) (endpointHeight upper).property]
  apply congrArg (fromPants p hp)
  refine Prod.ext (Subtype.ext ?_) (projIcc_val zero_le_one _)
  change ((2+min 0 (0:ℝ):ℝ):ℂ) * (θ:ℂ) = 2 * (θ:ℂ)
  norm_num

private theorem center_model (upper : Bool) (θ : Circle) :
    modelMap upper (center upper θ) = (θ,0,0) := by
  refine Prod.ext rfl (Prod.ext ?_ (NNReal.eq ?_)) <;>
    cases upper <;> norm_num [modelMap,center,normal,height,plane,diagonal,reflect,
      endpointHeight,AnnulusCorner.chart,AnnulusCorner.flat]
  all_goals rfl

private theorem center_model_mem (upper : Bool) (θ : Circle) :
    modelMap upper (center upper θ) ∈ modelPatch upper := by
  have e : signed upper (modelMap upper (center upper θ)) =
      (normal (center upper θ),height (center upper θ)) := (plane upper).symm_apply_apply _
  change |(signed upper _).1| < 1/4 ∧ |reflect upper (signed upper _).2| < 1/4
  rw [e]
  cases upper <;> norm_num [center,normal,height,reflect,endpointHeight]

private def nativeChart := restrictEmbedding (toBar p hp) (toBar_isClosedEmbedding p hp).isEmbedding
  (patch p hp) (isOpen_patch p hp) (patch_subset_range p hp)

private def modelChart (upper : Bool) := restrictEmbedding (modelMap upper) (modelMap_embedding upper)
  (modelPatch upper) (modelPatch_open upper) (modelPatch_subset_range upper)

/-- An actual boundary chart on the compact bar at either end of its attaching annulus.
The first coordinate records the physical meridian. The other coordinates are the diagonal
and flattened height of the signed pants and torus collar parameters. -/
def chart (upper : Bool) : OpenPartialHomeomorph (Bar p hp) Model :=
  (nativeChart p hp).symm.trans (modelChart upper)

/-- On the native block, the meridian and both transverse coordinates are explicit.
The upper chart uses the inward height measured from one. -/
theorem chart_coordinates (upper : Bool) (x : Block)
    (hx : toBar p hp x ∈ (chart p hp upper).source) :
    let v := if upper then 1 - height x else height x
    let q := chart p hp upper (toBar p hp x)
    (q.1,q.2.1,(q.2.2 : ℝ)) = (angle x, AnnulusCorner.chart (normal x-v,normal x+v)) := by
  have hb : x ∈ (nativeChart p hp).source := hx.1
  change ((modelMap upper ((nativeChart p hp).symm ((nativeChart p hp) x))).1,
    (modelMap upper ((nativeChart p hp).symm ((nativeChart p hp) x))).2.1,
    ((modelMap upper ((nativeChart p hp).symm ((nativeChart p hp) x))).2.2 : ℝ)) = _
  rw [(nativeChart p hp).left_inv hb]
  rfl

/-- Every point of the indicated endpoint circle lies in the source of the chart. -/
theorem mem_chart_source (upper : Bool) (θ : Circle) :
    fromPants p hp (pantsAnnulus (θ,endpointHeight upper)) ∈ (chart p hp upper).source := by
  rw [← center_toBar p hp upper θ]
  have hb : center upper θ ∈ (nativeChart p hp).source := by
    change toBar p hp _ ∈ patch p hp
    rw [center_toBar]
    exact attachment_mem_patch p hp _
  exact ⟨(nativeChart p hp).map_source hb, by
    change (nativeChart p hp).symm ((nativeChart p hp) (center upper θ)) ∈ (modelChart upper).source
    rw [(nativeChart p hp).left_inv hb]
    exact center_model_mem upper θ⟩

/-- On the endpoint itself the signed normal coordinates vanish and the angle is unchanged. -/
theorem chart_endpoint (upper : Bool) (θ : Circle) :
    chart p hp upper (fromPants p hp (pantsAnnulus (θ,endpointHeight upper))) = (θ,0,0) := by
  rw [← center_toBar p hp upper θ]
  change modelMap upper ((nativeChart p hp).symm ((nativeChart p hp) (center upper θ))) = _
  rw [(nativeChart p hp).left_inv]
  · exact center_model upper θ
  · change toBar p hp _ ∈ patch p hp
    rw [center_toBar]
    exact attachment_mem_patch p hp _

/-- Unfolding the compact block without rounding gives the signed radial and longitude
coordinates on the joined open annulus. -/
def signedProduct (x : Block) : Circle × ℝ × ℝ := (angle x, normal x, height x)

private theorem signedProduct_embedding : IsEmbedding signedProduct :=
  ((angle_cont.prodMk (normal_cont.prodMk height_cont)).isClosedEmbedding <| by
    intro x y he
    exact eq_of_coords (congrArg (fun q : Circle × ℝ × ℝ ↦ q.1) he)
      (congrArg (fun q : Circle × ℝ × ℝ ↦ q.2.1) he)
      (congrArg (fun q : Circle × ℝ × ℝ ↦ q.2.2) he)).isEmbedding

/-- The angular product interval between the two endpoint circles. -/
def interiorRegion : Set (Circle × ℝ × ℝ) :=
  {q | q.2.1 ∈ Ioo (-(1/4)) (1/4) ∧ q.2.2 ∈ Ioo 0 1}

private theorem interiorRegion_open : IsOpen interiorRegion :=
  (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))

private def interiorBlock (q : Circle × ℝ × ℝ) (hq : q ∈ interiorRegion) : Block :=
  ⟨(q.1, ⟨q.2.1,hq.1.1.le,hq.1.2.le⟩,
    ⟨q.2.2, by constructor <;> linarith [hq.2.1,hq.2.2]⟩),
    Or.inr ⟨hq.2.1.le,hq.2.2.le⟩⟩

private theorem toBar_mem_patch_of_signedProduct {x : Block} (hx : signedProduct x ∈ interiorRegion) :
    toBar p hp x ∈ patch p hp := by
  change normal x ∈ Ioo (-(1/4)) (1/4) ∧ height x ∈ Ioo 0 1 at hx
  exact (toBar_mem_patch_iff p hp x).mpr ⟨hx.1, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

/-- All native points strictly inside the two endpoint coordinate bounds lie in the actual chart. -/
theorem mem_chart_of_bounds (upper : Bool) (x : Block) (hs : |normal x| < 1 / 4)
    (ht : |if upper then 1 - height x else height x| < 1 / 4) :
    toBar p hp x ∈ (chart p hp upper).source := by
  have hn := abs_lt.mp hs
  have hv := abs_lt.mp ht
  have hb : x ∈ (nativeChart p hp).source := (toBar_mem_patch_iff p hp x).mpr ⟨hn, by
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hv <;>
      exact ⟨by linarith [hv.1,hv.2], by linarith [hv.1,hv.2]⟩⟩
  refine ⟨(nativeChart p hp).map_source hb, ?_⟩
  change (nativeChart p hp).symm ((nativeChart p hp) x) ∈ (modelChart upper).source
  rw [(nativeChart p hp).left_inv hb]
  change |(signed upper (modelMap upper x)).1| < _ ∧ |reflect upper (signed upper (modelMap upper x)).2| < _
  have he : signed upper (modelMap upper x) = (normal x,height x) := (plane upper).symm_apply_apply _
  rw [he]
  exact ⟨hs,ht⟩

theorem interiorRegion_subset_range : interiorRegion ⊆ range signedProduct :=
  fun q hq ↦ ⟨interiorBlock q hq,rfl⟩

private def productChart := restrictEmbedding signedProduct signedProduct_embedding
  interiorRegion interiorRegion_open interiorRegion_subset_range

/-- The signed product chart of the actual compact bar on the open joined annulus.
Its target contains both signs of the radial coordinate. -/
def interiorChart : OpenPartialHomeomorph (Bar p hp) (Circle × ℝ × ℝ) :=
  (nativeChart p hp).symm.trans productChart

theorem interiorChart_target : (interiorChart p hp).target = interiorRegion := by
  ext q
  refine ⟨fun h ↦ h.1,fun hq ↦ ?_⟩
  let x := interiorBlock q hq
  have hx : x ∈ productChart.source := hq
  refine ⟨hq,?_⟩
  change productChart.symm (productChart x) ∈ (nativeChart p hp).source
  rw [productChart.left_inv hx]
  exact toBar_mem_patch_of_signedProduct p hp hq

theorem interiorChart_toBar (x : Block) (hx : signedProduct x ∈ interiorRegion) :
    toBar p hp x ∈ (interiorChart p hp).source ∧ interiorChart p hp (toBar p hp x) = signedProduct x := by
  have hb : x ∈ (nativeChart p hp).source := toBar_mem_patch_of_signedProduct p hp hx
  have hi := (nativeChart p hp).left_inv hb
  refine ⟨⟨(nativeChart p hp).map_source hb,?_⟩,?_⟩
  · change (nativeChart p hp).symm ((nativeChart p hp) x) ∈ productChart.source
    rwa [hi]
  · change productChart ((nativeChart p hp).symm ((nativeChart p hp) x)) = _
    rw [hi]
    rfl

/-- The original annulus at every strictly intermediate height maps to the signed
zero slice with its actual meridian and longitude parameters. -/
theorem interiorChart_annulus (θ : Circle) (t : I) (ht : (t : ℝ) ∈ Ioo 0 1) :
    fromPants p hp (pantsAnnulus (θ,t)) ∈ (interiorChart p hp).source ∧
      interiorChart p hp (fromPants p hp (pantsAnnulus (θ,t))) = (θ,0,t.val) := by
  have hq : (θ,(0:ℝ),t.val) ∈ interiorRegion := ⟨by constructor <;> norm_num,ht⟩
  let x := interiorBlock (θ,0,t.val) hq
  have he : toBar p hp x = fromPants p hp (pantsAnnulus (θ,t)) := by
    rw [toBar_pants p hp x (show normal x ≤ 0 from le_rfl) t.property]
    apply congrArg (fromPants p hp)
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((2+min 0 (0:ℝ):ℝ):ℂ) * (θ:ℂ) = 2 * (θ:ℂ)
    norm_num
  rw [← he]
  exact interiorChart_toBar p hp x hq

private theorem diagonal_ne_zero (upper : Bool) (z : ℝ × ℝ) (hz : z.2 ∈ Ioo 0 1) :
    diagonal upper z ≠ (0,0) := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change z.1 - reflect upper z.2 = 0 at h₁
  change z.1 + reflect upper z.2 = 0 at h₂
  cases upper <;> simp [reflect] at h₁ h₂ <;> linarith [hz.1,hz.2]

/-- The diagonal map entering the endpoint rounding misses the origin throughout
the open longitude interval. Its inverse is smooth on the punctured normal plane. -/
theorem plane_smooth_on_open_strip (upper : Bool) :
    ContDiffOn ℝ ∞ (plane upper) {q | q.2 ∈ Ioo 0 1} ∧
    ContDiffOn ℝ ∞ (plane upper).symm ({(0,0)} : Set (ℝ × ℝ))ᶜ := by
  have hd : ContDiff ℝ ∞ (diagonal upper) := by
    cases upper <;> change ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (_, _)) <;>
      simp only [reflect, Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  have hi : ContDiff ℝ ∞ (diagonal upper).symm := by
    cases upper <;> change ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (_, _)) <;>
      simp only [reflect, Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  refine ⟨AnnulusCorner.chart_smooth_off_corner.1.comp hd.contDiffOn ?_,
    hi.comp_contDiffOn AnnulusCorner.chart_smooth_off_corner.2⟩
  exact fun z hz ↦ diagonal_ne_zero upper z hz

theorem plane_height_pos_on_open_strip (upper : Bool) (z : ℝ × ℝ) (hz : z.2 ∈ Ioo 0 1) :
    0 < (plane upper z).2 := by
  have hv : 0 < reflect upper z.2 := by cases upper <;> simp [reflect] <;> linarith [hz.1,hz.2]
  refine lt_of_le_of_ne ((plane_nonneg upper z).mpr (.inr hv.le)) ?_
  intro h
  have he : AnnulusCorner.chart (diagonal upper z) = ((plane upper z).1,0) := Prod.ext rfl h.symm
  have hi := AnnulusCorner.chart.symm_apply_apply (diagonal upper z)
  rw [he, AnnulusCorner.chart_symm_boundary] at hi
  have h₁ := congrArg Prod.fst hi
  have h₂ := congrArg Prod.snd hi
  change (plane upper z).1 = z.1 - reflect upper z.2 at h₁
  change -|(plane upper z).1| = z.1 + reflect upper z.2 at h₂
  rw [h₁] at h₂
  linarith [neg_le_abs (z.1 - reflect upper z.2)]


end ExoticS4.KnotBar.Satellite.MarkedSatellite.AnnulusEndpoint
