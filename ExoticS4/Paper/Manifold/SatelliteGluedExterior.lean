import ExoticS4.Paper.Manifold.SatelliteInteriorComparison
import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# The smooth compact satellite exterior

The two native pieces away from their common torus, together with the signed
torus cylinder, cover the actual topological pushout. The positive and negative
halves of the cylinder match its two marked peripheral charts.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open ExteriorComparison CompanionSeam

/-- The signed cylinder meets its central torus in the original identified torus
with its given pair of angular coordinates. -/
theorem exteriorChart_zero (p : ℕ) (hp : Odd p) (q : Circle × Circle) :
    exteriorChart p hp (q,⟨0,by norm_num,by norm_num⟩) = fromLink p hp (FourPlat.crossingBoundary q) := by
  exact (exteriorChart_link p hp (q,⟨0,by norm_num,by norm_num⟩)).trans
    (congrArg (fromLink p hp) (isCollar_linkHalf.apply_zero q))

namespace ExteriorAtlas

private def linkOpen : Opens FourPlat.Exterior :=
  ⟨(range FourPlat.crossingBoundary)ᶜ, (isCompact_range FourPlat.crossingBoundary.continuous).isClosed.isOpen_compl⟩

private def companionOpen (p : ℕ) (hp : Odd p) : Opens (Companion p hp) :=
  ⟨(range (companionBoundary p hp))ᶜ, (isCompact_range (companionBoundary p hp).continuous).isClosed.isOpen_compl⟩

private def left (p : ℕ) (hp : Odd p) (v : linkOpen) : Exterior p hp := fromLink p hp v.val

private def right (p : ℕ) (hp : Odd p) (v : companionOpen p hp) : Exterior p hp := fromCompanion p hp v.val

private theorem left_range (p : ℕ) (hp : Odd p) :
    range (left p hp) = (range (fromCompanion p hp))ᶜ := by
  ext x
  constructor
  · rintro ⟨l,rfl⟩ ⟨k,hk⟩
    obtain ⟨q,hq,-⟩ := (identify_iff p hp l.val k).mp hk.symm
    exact l.property ⟨q,hq⟩
  · intro hx
    obtain ⟨l,rfl⟩ | hc := (covers p hp).symm ▸ mem_univ x
    · refine ⟨⟨l,?_⟩,rfl⟩
      rintro ⟨q,rfl⟩
      exact hx ⟨companionBoundary p hp q,(identify p hp q).symm⟩
    · exact (hx hc).elim

private theorem right_range (p : ℕ) (hp : Odd p) :
    range (right p hp) = (range (fromLink p hp))ᶜ := by
  ext x
  constructor
  · rintro ⟨k,rfl⟩ ⟨l,hl⟩
    obtain ⟨q,-,hq⟩ := (identify_iff p hp l k.val).mp hl
    exact k.property ⟨q,hq⟩
  · intro hx
    obtain hl | ⟨k,rfl⟩ := (covers p hp).symm ▸ mem_univ x
    · exact (hx hl).elim
    · refine ⟨⟨k,?_⟩,rfl⟩
      rintro ⟨q,rfl⟩
      exact hx ⟨FourPlat.crossingBoundary q,identify p hp q⟩

private theorem left_open (p : ℕ) (hp : Odd p) : IsOpenEmbedding (left p hp) :=
  ⟨(fromLink_closed p hp).isEmbedding.comp linkOpen.isOpenEmbedding'.isEmbedding,
   left_range p hp ▸ (fromCompanion_closed p hp).isClosed_range.isOpen_compl⟩

private theorem right_open (p : ℕ) (hp : Odd p) : IsOpenEmbedding (right p hp) :=
  ⟨(fromCompanion_closed p hp).isEmbedding.comp (companionOpen p hp).isOpenEmbedding'.isEmbedding,
   right_range p hp ▸ (fromLink_closed p hp).isClosed_range.isOpen_compl⟩

/-- The open interval of signed depths in the original torus seam. -/
def signedDepths : Opens ℝ := ⟨Ioo (-1 : ℝ) 1,isOpen_Ioo⟩
private abbrev Strip := (Circle × Circle) × signedDepths
private abbrev TorusModel := (𝓡 1).prod (𝓡 1)
private abbrev StripModel := TorusModel.prod 𝓘(ℝ)

private def move (q : Strip) : positiveDomain :=
  ⟨(q.1,q.2.val + 2),by change 0 < q.2.val + 2; linarith [q.2.property.1]⟩

private theorem move_local : IsLocalDiffeomorph StripModel StripModel ∞ move := by
  let d : ℝ ≃ₘ[ℝ] ℝ := {
    toFun := fun t ↦ t + 2, invFun := fun t ↦ t - 2
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  have ho : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : signedDepths ↦ t.val + 2) := fun t ↦
    (isLocalDiffeomorph_subtype_val t).comp (hg := d.isLocalDiffeomorph _)
  have hh := (Diffeomorph.refl TorusModel (Circle × Circle) ∞).isLocalDiffeomorph.prodMap ho
  exact fun q ↦ IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : positiveDomain → (Circle × Circle) × ℝ))
    (e := move) (hh q) (isLocalDiffeomorph_subtype_val _) (hh.contMDiff.continuous.subtype_mk _).continuousAt

private def shifted (q : Strip) : FourPlat.Exterior := linkPositive (move q)

private theorem shifted_local : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ shifted := fun q ↦
  (move_local q).comp (hg := linkPositive_local _)

private theorem shifted_injective : Function.Injective shifted := by
  intro x y he
  have hh := (FourPlat.tubes_isNeighborhood.neighborhood 1).isBicollar_halveBicollar.isOpenEmbedding.injective
    (congrArg (Subtype.val : FourPlat.Exterior → CompanionSphere) he)
  exact Prod.ext (FourPlat.crossingCoordinates.injective (congrArg Prod.fst hh))
    (Subtype.ext (add_right_cancel (congrArg Prod.snd hh)))

private def middleOpen : Opens FourPlat.Exterior := ⟨range shifted,shifted_local.isOpenMap.isOpen_range⟩

private def shiftChart : Strip ≃ₘ⟮StripModel,𝓡∂ 3⟯ middleOpen := by
  let g : Strip → middleOpen := fun q ↦ ⟨shifted q,mem_range_self q⟩
  have hg : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ g := fun q ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : middleOpen → FourPlat.Exterior))
      (e := g) (shifted_local q) (isLocalDiffeomorph_subtype_val _) (shifted_local.contMDiff.continuous.subtype_mk _).continuousAt
  exact hg.diffeomorphOfBijective ⟨fun _ _ h ↦ shifted_injective (congrArg Subtype.val h),
    fun ⟨_,q,hq⟩ ↦ ⟨q,Subtype.ext hq⟩⟩

private def middle (p : ℕ) (hp : Odd p) (q : middleOpen) : Exterior p hp :=
  exteriorChart p hp (shiftChart.symm q)

private theorem middle_shift (p : ℕ) (hp : Odd p) (q : Strip) :
    middle p hp (shiftChart q) = exteriorChart p hp q :=
  congrArg (exteriorChart p hp) (shiftChart.symm_apply_apply q)

private theorem middle_open (p : ℕ) (hp : Odd p) : IsOpenEmbedding (middle p hp) :=
  (exteriorChart_isOpenEmbedding p hp).comp shiftChart.symm.toHomeomorph.isOpenEmbedding

private theorem covers_three (p : ℕ) (hp : Odd p) (x : Exterior p hp) :
    x ∈ range (left p hp) ∨ x ∈ range (right p hp) ∨ x ∈ range (middle p hp) := by
  by_cases hl : x ∈ range (left p hp)
  · exact Or.inl hl
  by_cases hr : x ∈ range (right p hp)
  · exact Or.inr (Or.inl hr)
  rw [left_range,mem_compl_iff,not_not] at hl
  rw [right_range,mem_compl_iff,not_not] at hr
  obtain ⟨l,rfl⟩ := hr
  obtain ⟨k,hk⟩ := hl
  obtain ⟨u,rfl,-⟩ := (identify_iff p hp l k).mp hk.symm
  refine Or.inr (Or.inr ⟨shiftChart (u,⟨0,by norm_num,by norm_num⟩),?_⟩)
  unfold middle
  rw [Diffeomorph.symm_apply_apply]
  exact exteriorChart_zero p hp u

private def bankDepths : Opens ℝ := ⟨Ioo (0 : ℝ) 1,isOpen_Ioo⟩
private abbrev Bank := (Circle × Circle) × bankDepths

private def pos (q : Bank) : positiveDomain := ⟨(q.1,q.2.val),q.2.property.1⟩

private def signed (negate : Bool) (q : Bank) : Strip :=
  (q.1,⟨if negate then -q.2.val else q.2.val,by
    rcases q.2.property with ⟨hl,hu⟩
    cases negate <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith⟩)

private theorem pos_local : IsLocalDiffeomorph StripModel StripModel ∞ pos := by
  have H := (Diffeomorph.refl TorusModel (Circle × Circle) ∞).isLocalDiffeomorph.prodMap
    (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ)) (n := ∞) (U := bankDepths))
  exact fun q ↦ IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : positiveDomain → (Circle × Circle) × ℝ))
    (e := pos) (H q) (isLocalDiffeomorph_subtype_val _) (H.contMDiff.continuous.subtype_mk _).continuousAt

private theorem signed_local (negate : Bool) : IsLocalDiffeomorph StripModel StripModel ∞ (signed negate) := by
  let d : ℝ ≃ₘ[ℝ] ℝ := {
    toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg
    contMDiff_toFun := contDiff_neg.contMDiff, contMDiff_invFun := contDiff_neg.contMDiff }
  let f (z : bankDepths) : signedDepths := ⟨if negate then -z.val else z.val,(signed negate ((1,1),z)).2.property⟩
  have H : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ ((Subtype.val : signedDepths → ℝ) ∘ f) := by
    cases negate
    · exact isLocalDiffeomorph_subtype_val
    · exact fun z ↦ (isLocalDiffeomorph_subtype_val z).comp (hg := d.isLocalDiffeomorph _)
  have hf : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ f := fun z ↦
    IsLocalDiffeomorphAt.of_comp_left (e := f) (f := (Subtype.val : signedDepths → ℝ)) (H z)
      (isLocalDiffeomorph_subtype_val _) (H.contMDiff.continuous.subtype_mk _).continuousAt
  exact (Diffeomorph.refl TorusModel (Circle × Circle) ∞).isLocalDiffeomorph.prodMap hf

private def midBank (negate : Bool) (q : Bank) : middleOpen := shiftChart (signed negate q)
private theorem midBank_local (negate : Bool) : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ (midBank negate) :=
  fun q ↦ (signed_local negate q).comp (hg := shiftChart.isLocalDiffeomorph _)

private def leftBank (q : Bank) : linkOpen :=
  ⟨linkPositive (pos q),by
    rintro ⟨u,hu⟩
    let a : (Circle × Circle) × Ico (0 : ℝ) 1 := (q.1,⟨q.2.val,q.2.property.1.le,q.2.property.2⟩)
    have h : linkHalf (u,0) = linkHalf a := (isCollar_linkHalf.apply_zero u).trans hu
    have hh := congrArg (fun z : (Circle × Circle) × Ico (0 : ℝ) 1 ↦ z.2.val)
      (isCollar_linkHalf.isOpenEmbedding.injective h)
    exact q.2.property.1.ne' hh.symm⟩

private def rightBank (p : ℕ) (hp : Odd p) (q : Bank) : companionOpen p hp :=
  ⟨companionPositive p hp (pos q),by
    rintro ⟨u,hu⟩
    let a : (Circle × Circle) × Ico (0 : ℝ) 1 := (q.1,⟨q.2.val,q.2.property.1.le,q.2.property.2⟩)
    have h : companionHalf p hp (u,0) = companionHalf p hp a := ((isCollar_companionHalf p hp).apply_zero u).trans hu
    have hh := congrArg (fun z : (Circle × Circle) × Ico (0 : ℝ) 1 ↦ z.2.val)
      ((isCollar_companionHalf p hp).isOpenEmbedding.injective h)
    exact q.2.property.1.ne' hh.symm⟩

private theorem leftBank_local : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ leftBank := by
  have H : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ (linkPositive ∘ pos) :=
    fun q ↦ (pos_local q).comp (hg := linkPositive_local _)
  exact fun q ↦ IsLocalDiffeomorphAt.of_comp_left (e := leftBank) (f := (Subtype.val : linkOpen → FourPlat.Exterior))
    (H q) (isLocalDiffeomorph_subtype_val _) (H.contMDiff.continuous.subtype_mk _).continuousAt

private theorem rightBank_local (p : ℕ) (hp : Odd p) : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ (rightBank p hp) := by
  have H : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ (companionPositive p hp ∘ pos) :=
    fun q ↦ (pos_local q).comp (hg := companionPositive_local p hp _)
  exact fun q ↦ IsLocalDiffeomorphAt.of_comp_left (e := rightBank p hp) (f := (Subtype.val : companionOpen p hp → Companion p hp))
    (H q) (isLocalDiffeomorph_subtype_val _) (H.contMDiff.continuous.subtype_mk _).continuousAt

private theorem left_bank_eq (p : ℕ) (hp : Odd p) (q : Bank) :
    middle p hp (midBank false q) = left p hp (leftBank q) := by
  unfold middle midBank
  rw [Diffeomorph.symm_apply_apply]
  exact exteriorChart_link p hp (q.1,⟨q.2.val,q.2.property.1.le,q.2.property.2⟩)

private theorem right_bank_eq (p : ℕ) (hp : Odd p) (q : Bank) :
    middle p hp (midBank true q) = right p hp (rightBank p hp q) := by
  unfold middle midBank
  rw [Diffeomorph.symm_apply_apply]
  exact exteriorChart_companion p hp (q.1,⟨q.2.val,q.2.property.1.le,q.2.property.2⟩)

private theorem left_overlap (p : ℕ) (hp : Odd p) {m : middleOpen} {l : linkOpen}
    (h : middle p hp m = left p hp l) : ∃ q : Bank, midBank false q = m ∧ leftBank q = l := by
  obtain ⟨⟨u,t⟩,rfl⟩ := shiftChart.surjective m
  by_cases ht : 0 < (t : ℝ)
  · let q : Bank := (u,⟨t.val,ht,t.property.2⟩)
    exact ⟨q,rfl,(left_open p hp).injective ((left_bank_eq p hp q).symm.trans h)⟩
  · have hs : IsCollar.signedInr (u,⟨-t.val,neg_nonneg.mpr (le_of_not_gt ht),by linarith [t.property.1]⟩) =
        (u,t) := Prod.ext rfl (Subtype.ext (neg_neg _))
    let a : (Circle × Circle) × Ico (0 : ℝ) 1 :=
      (u,⟨-t.val,neg_nonneg.mpr (le_of_not_gt ht),by linarith [t.property.1]⟩)
    have hh := exteriorChart_companion p hp a
    have hc : left p hp l ∈ range (fromCompanion p hp) := by
      refine ⟨companionHalf p hp a,?_⟩
      exact hh.symm.trans ((congrArg (exteriorChart p hp) hs).trans ((middle_shift p hp (u,t)).symm.trans h))
    exact (show left p hp l ∉ range (fromCompanion p hp) from (Set.ext_iff.mp (left_range p hp) _).mp (mem_range_self l)) hc |>.elim

private theorem right_overlap (p : ℕ) (hp : Odd p) {m : middleOpen} {v : companionOpen p hp}
    (h : middle p hp m = right p hp v) : ∃ q : Bank, midBank true q = m ∧ rightBank p hp q = v := by
  obtain ⟨⟨u,t⟩,rfl⟩ := shiftChart.surjective m
  by_cases ht : (t : ℝ) < 0
  · let q : Bank := (u,⟨-t.val,neg_pos.mpr ht,by linarith [t.property.1]⟩)
    have he : midBank true q = shiftChart (u,t) := congrArg shiftChart (Prod.ext rfl (Subtype.ext (neg_neg _)))
    exact ⟨q,he,(right_open p hp).injective ((right_bank_eq p hp q).symm.trans ((congrArg (middle p hp) he).trans h))⟩
  · let a : (Circle × Circle) × Ico (0 : ℝ) 1 := (u,⟨t.val,le_of_not_gt ht,t.property.2⟩)
    have hl : right p hp v ∈ range (fromLink p hp) := by
      refine ⟨linkHalf a,?_⟩
      exact (exteriorChart_link p hp a).symm.trans ((middle_shift p hp (u,t)).symm.trans h)
    exact (show right p hp v ∉ range (fromLink p hp) from (Set.ext_iff.mp (right_range p hp) _).mp (mem_range_self v)) hl |>.elim

private theorem transition {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 3) X] [ChartedSpace (EuclideanHalfSpace 3) Y]
    {a : Bank → X} {b : Bank → Y} {f : X → P} {g : Y → P}
    (ha : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ a) (hb : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ b)
    (he : ∀ q, f (a q) = g (b q)) (q : Bank) :
    ∃ T : X → Y, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ T (a q) ∧ g ∘ T =ᶠ[𝓝 (a q)] f := by
  let k := (ha q).localInverse
  refine ⟨b ∘ k,(hb _).contMDiffAt.comp _ (ha q).contMDiffAt_localInverse,?_⟩
  filter_upwards [(ha q).localInverse_eventuallyEq_right] with x hx
  exact (he (k x)).symm.trans (congrArg f hx)

private inductive Piece where | link | companion | seam

private abbrev Source (p : ℕ) (hp : Odd p) : Piece → Type
  | .link => linkOpen
  | .companion => companionOpen p hp
  | .seam => middleOpen

private instance (p : ℕ) (hp : Odd p) (j : Piece) : TopologicalSpace (Source p hp j) := by
  cases j <;> dsimp [Source] <;> infer_instance
private instance (p : ℕ) (hp : Odd p) (j : Piece) : ChartedSpace (EuclideanHalfSpace 3) (Source p hp j) := by
  cases j <;> dsimp [Source] <;> infer_instance
private instance (p : ℕ) (hp : Odd p) (j : Piece) : IsManifold (𝓡∂ 3) ∞ (Source p hp j) := by
  cases j <;> dsimp [Source] <;> infer_instance

private def incl (p : ℕ) (hp : Odd p) : (j : Piece) → Source p hp j → Exterior p hp
  | .link => left p hp
  | .companion => right p hp
  | .seam => middle p hp

private theorem incl_open (p : ℕ) (hp : Odd p) : ∀ j, IsOpenEmbedding (incl p hp j)
  | .link => left_open p hp
  | .companion => right_open p hp
  | .seam => middle_open p hp

private theorem incl_cover (p : ℕ) (hp : Odd p) (x : Exterior p hp) : ∃ j y, incl p hp j y = x := by
  rcases covers_three p hp x with ⟨y,h⟩ | ⟨y,h⟩ | ⟨y,h⟩
  · exact ⟨.link,y,h⟩
  · exact ⟨.companion,y,h⟩
  · exact ⟨.seam,y,h⟩

private theorem left_ne_right (p : ℕ) (hp : Odd p) (l : linkOpen) (v : companionOpen p hp) :
    left p hp l ≠ right p hp v := fun h ↦
  (show left p hp l ∉ range (fromCompanion p hp) from (Set.ext_iff.mp (left_range p hp) _).mp (mem_range_self l)) ⟨v.val,h.symm⟩

private theorem overlap_smooth (p : ℕ) (hp : Odd p) (i j : Piece)
    (x : Source p hp i) (y : Source p hp j) (h : incl p hp i x = incl p hp j y) :
    ∃ T : Source p hp i → Source p hp j, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ T x ∧ incl p hp j ∘ T =ᶠ[𝓝 x] incl p hp i := by
  cases i <;> cases j
  case link.link | companion.companion | seam.seam => exact ⟨id,contMDiffAt_id,Filter.EventuallyEq.rfl⟩
  case link.companion => exact (left_ne_right p hp x y h).elim
  case companion.link => exact (left_ne_right p hp y x h.symm).elim
  case link.seam =>
    obtain ⟨q,hy,hx⟩ := left_overlap p hp h.symm
    subst x
    exact transition leftBank_local (midBank_local false) (fun u ↦ (left_bank_eq p hp u).symm) q
  case companion.seam =>
    obtain ⟨q,hy,hx⟩ := right_overlap p hp h.symm
    subst x
    exact transition (rightBank_local p hp) (midBank_local true) (fun u ↦ (right_bank_eq p hp u).symm) q
  case seam.link =>
    obtain ⟨q,hx,hy⟩ := left_overlap p hp h
    subst x
    exact transition (midBank_local false) leftBank_local (left_bank_eq p hp) q
  case seam.companion =>
    obtain ⟨q,hx,hy⟩ := right_overlap p hp h
    subst x
    exact transition (midBank_local true) (rightBank_local p hp) (right_bank_eq p hp) q

/-- The actual satellite exterior, charted by the link, the companion, and their signed seam. -/
instance exteriorChartedSpace (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace 3) (Exterior p hp) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (incl_open p hp) (incl_cover p hp)

/-- The compact topological satellite pushout is smooth with boundary in the atlas from
the two selected knot exteriors and their marked crossing-to-companion identification. -/
instance exteriorIsManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ 3) ∞ (Exterior p hp) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (incl_open p hp) (incl_cover p hp) (overlap_smooth p hp)

private theorem incl_local (p : ℕ) (hp : Odd p) (i : Piece) :
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (incl p hp i) :=
  TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (incl_open p hp) (incl_cover p hp) (overlap_smooth p hp) i

/-- The link constituent map is a local diffeomorphism off its attaching torus,
including points of the unglued boundary component. -/
theorem fromLink_local (p : ℕ) (hp : Odd p) (l : FourPlat.Exterior) (hl : l ∉ range FourPlat.crossingBoundary) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fromLink p hp) l := by
  let y : linkOpen := ⟨l,hl⟩
  exact IsLocalDiffeomorphAt.of_comp_right (e := (Subtype.val : linkOpen → FourPlat.Exterior)) (f := fromLink p hp)
    (incl_local p hp .link y) (isLocalDiffeomorph_subtype_val y)

/-- The companion constituent map is a local diffeomorphism off its peripheral torus. -/
theorem fromCompanion_local (p : ℕ) (hp : Odd p) (v : Companion p hp) (hv : v ∉ range (companionBoundary p hp)) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fromCompanion p hp) v := by
  let y : companionOpen p hp := ⟨v,hv⟩
  exact IsLocalDiffeomorphAt.of_comp_right (e := (Subtype.val : companionOpen p hp → Companion p hp)) (f := fromCompanion p hp)
    (incl_local p hp .companion y) (isLocalDiffeomorph_subtype_val y)

/-- The entire signed seam chart is a local diffeomorphism in its original torus
angles and depth, including the identified zero slice. -/
theorem exteriorChart_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡∂ 3) ∞
      (fun z : (Circle × Circle) × signedDepths ↦ exteriorChart p hp z) := by
  rw [show (fun z : Strip ↦ exteriorChart p hp z) = middle p hp ∘ shiftChart from funext (fun z ↦ (middle_shift p hp z).symm)]
  exact fun z ↦ (shiftChart.isLocalDiffeomorph z).comp (hg := incl_local p hp .seam _)

private theorem companion_noboundary (p : ℕ) (hp : Odd p) (v : companionOpen p hp) :
    ¬ (𝓡∂ 3).IsBoundaryPoint v.val := by
  let T := companionTube (companionKnot p hp)
  intro h
  change v.val ∈ (𝓡∂ 3).boundary (Companion p hp) at h
  rw [T.peripheralTube_isNeighborhood.boundary_exteriorChartedSpace] at h
  obtain ⟨q,hq⟩ := h
  apply v.property
  refine ⟨T.gluingCoordinates.symm q,Subtype.ext ?_⟩
  change (T.collaredTube_isNeighborhood.exteriorFrontierHomeomorph (T.gluingCoordinates (T.gluingCoordinates.symm q))).val = _
  rw [Homeomorph.apply_symm_apply,T.collaredTube_isNeighborhood.coe_exteriorFrontierHomeomorph_apply]
  exact hq

private theorem knot_off_crossing (p : ℕ) (hp : Odd p) (q : Circle × Circle) :
    FourPlat.boundaryMap 0 q ∉ range FourPlat.crossingBoundary := by
  rintro ⟨u,hu⟩
  exact disjoint_left.mp (knotBoundary_disjoint p hp) (mem_range_self q)
    ⟨companionBoundary p hp u,(identify p hp u).symm.trans (congrArg (fromLink p hp) hu)⟩

/-- The intrinsic boundary of the smooth satellite exterior is exactly the originally
marked unglued four-plat torus. The crossing and companion tori lie in the interior
after gluing. -/
theorem boundary_eq_knotBoundary (p : ℕ) (hp : Odd p) :
    (𝓡∂ 3).boundary (Exterior p hp) = range (knotBoundary p hp) := by
  ext x
  constructor
  · intro hx
    rcases covers_three p hp x with ⟨l,rfl⟩ | ⟨v,rfl⟩ | ⟨m,rfl⟩
    · have hL : (𝓡∂ 3).IsBoundaryPoint l.val :=
        ((fromLink_local p hp l.val l.property).isBoundaryPoint_iff (by simp)).mpr hx
      obtain ⟨⟨i,u⟩,hu⟩ := FourPlat.boundaryTori.surjective ⟨l.val,hL⟩
      have hh : FourPlat.boundaryMap i u = l.val := congrArg Subtype.val hu
      fin_cases i
      · exact ⟨u,congrArg (fromLink p hp) hh⟩
      · exfalso
        exact l.property ⟨FourPlat.crossingCoordinates.symm u,
          (congrArg (FourPlat.boundaryMap 1) (FourPlat.crossingCoordinates.apply_symm_apply u)).trans hh⟩
    · exact (companion_noboundary p hp v
        (((fromCompanion_local p hp v.val v.property).isBoundaryPoint_iff (by simp)).mpr hx)).elim
    · obtain ⟨z,rfl⟩ := shiftChart.surjective m
      change (𝓡∂ 3).IsBoundaryPoint (middle p hp (shiftChart z)) at hx
      rw [middle_shift] at hx
      have hi : (𝓡∂ 3).IsInteriorPoint (exteriorChart p hp z) :=
        ((exteriorChart_local p hp z).isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint
      exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).mp hx hi).elim
  · rintro ⟨q,rfl⟩
    exact ((fromLink_local p hp _ (knot_off_crossing p hp q)).isBoundaryPoint_iff (by simp)).mp
      (FourPlat.boundaryTori ⟨0,q⟩).property

/-- The surviving marked torus parametrizes the intrinsic boundary of the satellite exterior. -/
def boundaryTorus (p : ℕ) (hp : Odd p) :
    (Circle × Circle) ≃ₜ (𝓡∂ 3).boundary (Exterior p hp) :=
  (knotBoundary_closed p hp).isEmbedding.toHomeomorph.trans
    (.setCongr (boundary_eq_knotBoundary p hp).symm)

@[simp] theorem boundaryTorus_apply_coe (p : ℕ) (hp : Odd p) (q : Circle × Circle) :
    (boundaryTorus p hp q).val = knotBoundary p hp q := rfl

end ExteriorAtlas
end ExoticS4.KnotBar.Satellite.MarkedSatellite
