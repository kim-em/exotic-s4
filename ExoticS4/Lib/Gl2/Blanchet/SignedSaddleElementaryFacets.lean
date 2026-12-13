module

public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleClosingCorners
public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleClosureSurfaces

/-!
# Sewn facets for arbitrary elementary saddle closures

Transport the actual external elementary closure of an arbitrary compatible
prefoam to the two finite sewing graphs. This retains its complete facet
quotient, Euler characteristics, genera and dot sums (BHPW (2.10),
l.514–523, 728–747, 774).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

/-- The elementary closing prefoams in the general boundary-state
expansion (BHPW l.728–747, 774). -/
abbrev externalElementary (G : WebPrefoam web)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) : WebPrefoam web :=
  (WebCutBoundary.ofPrefoam G).external.elementary b

/-- The original segments and unsewn circles of an elementary closure
are finite (BHPW l.458–487). -/
local instance (F : WebPrefoam web) (red : Bool) : Fintype (F.intervals.Segment red) :=
  Fintype.ofFinite _
local instance (F : WebPrefoam web) (red : Bool) :
    Fintype (F.UnsewnCircle (.refl web) red) := Fintype.ofFinite _
local instance (red : Bool) : Fintype (web.CircleOf red) := Fintype.ofFinite _
local instance (F : WebPrefoam web) (red : Bool) :
    Fintype ((F.corners red).Boundary Empty) := (F.corners red).instFintypeBoundaryOfFinite _

local instance (s c red : Bool) :
    Fintype (((foam s c).corners red).Boundary (foam s c).BindingCircle) :=
  ((foam s c).corners red).instFintypeBoundaryOfFinite _
local instance (G : WebPrefoam web)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool) :
    Fintype ((externalElementary G b).intervals.Segment red) := Fintype.ofFinite _
local instance (G : WebPrefoam web)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool) :
    Fintype ((externalElementary G b).UnsewnCircle (.refl web) red) := Fintype.ofFinite _

local instance (red : Bool) : Fintype {e : web.Edge // web.redEdge e = red} :=
  match red with
  | false => inferInstanceAs (Fintype web.BlueEdge)
  | true => inferInstanceAs (Fintype web.RedEdge)

/-- The disk enumeration with the actual elementary surface component
as its domain (BHPW l.458–487, 514–523, 728–747). -/
def externalDiskFacetEquiv (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool) :
    ((externalElementary G b).surface red).Component ≃ DiskIndex (closingSaddle G) red :=
  closingDiskFacetEquiv c G h red

/-- The arbitrary closing disk enumeration retains every regular-edge
attachment. Both its endpoints and its corner cycle are transported
(BHPW l.458–487, 514–523). -/
theorem closingDiskFacetEquiv_regular (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool)
    (e : {e : web.Edge // web.redEdge e = red}) :
    externalDiskFacetEquiv c G h b red ((externalElementary G b).regularFacet red (.inl e)) =
      edgeDisk (closingSaddle G) red e := by
  cases red <;> rfl

/-- The actual sewn components for any elementary closing prefoam are
exactly the computed finite components. There is no restriction on
the interval type of the original prefoam (BHPW l.514–523, 728–747). -/
def elementarySewnFacetEquiv (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool) :
    PartialComposition.Facet (foam s c) (externalElementary G b) (.refl web) (.refl web) red ≃
      SewnIndex s (closingSaddle G) red :=
  (FacetGraph.relabel (diskFacetEquiv s c red) (externalDiskFacetEquiv c G h b red)
    (Equiv.sumEmpty _ _)
    (by
      rintro (e | z)
      · exact diskFacetEquiv_regular s c red e
      · exact z.val.elim)
    (by
      rintro (e | z)
      · exact closingDiskFacetEquiv_regular c G h b red e
      · exact z.val.elim)).trans (diskComponentEquiv s (closingSaddle G) red)

/-- Every original disk retains its actual quotient class under the
finite facet comparison (BHPW l.458–487, 514–523). -/
theorem elementarySewnFacetEquiv_class (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool)
    (v : ((foam s c).surface red).Component ⊕ ((externalElementary G b).surface red).Component) :
    elementarySewnFacetEquiv s c G h b red
      (PartialComposition.facetClass (foam s c) (externalElementary G b)
        (.refl web) (.refl web) red v) =
      sewnLabel s (closingSaddle G) red
        ((Equiv.sumCongr (diskFacetEquiv s c red) (externalDiskFacetEquiv c G h b red)) v) := rfl

/-- The original disks in each arbitrary elementary sewn component
are precisely the corresponding finite fiber (BHPW l.514–523, 597–613). -/
def elementaryOriginalDiskFiberEquiv (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool)
    (K : PartialComposition.Facet (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red) :
    {v // PartialComposition.facetClass (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red v = K} ≃
      {v // sewnLabel s (closingSaddle G) red v = elementarySewnFacetEquiv s c G h b red K} :=
  Equiv.subtypeEquiv (Equiv.sumCongr (diskFacetEquiv s c red) (externalDiskFacetEquiv c G h b red))
    (fun v => ((elementarySewnFacetEquiv s c G h b red).injective.eq_iff).symm.trans
      (Iff.of_eq (congrArg (fun z => z = elementarySewnFacetEquiv s c G h b red K)
        (elementarySewnFacetEquiv_class s c G h b red v))))

/-- Each original sewing interval has its computed finite facet
attachment (BHPW l.514–523, 597–613). -/
theorem elementarySewnFacetEquiv_edge (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool)
    (e : {e : web.Edge // web.redEdge e = red}) :
    elementarySewnFacetEquiv s c G h b red
      (PartialComposition.facetClass (foam s c) (externalElementary G b)
        (.refl web) (.refl web) red (.inl ((foam s c).regularFacet red (.inl e)))) =
      sewnLabel s (closingSaddle G) red (.inl (edgeDisk s red e)) := by
  rw [elementarySewnFacetEquiv_class]
  change sewnLabel s (closingSaddle G) red (.inl (diskFacetEquiv s c red _)) = _
  rw [diskFacetEquiv_regular]

/-- The arbitrary elementary closure has exactly the same componentwise
Euler characteristic as its canonical finite graph. The input disks
and the sewing intervals are counted on their actual components
(BHPW (2.18), l.597–613, 728–747). -/
theorem elementarySewnEulerChar_eq (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool)
    (K : PartialComposition.Facet (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red) :
    PartialComposition.eulerChar (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red K =
      (originalDiskCount s (closingSaddle G) red (elementarySewnFacetEquiv s c G h b red K) : ℤ) -
        sewingIntervalCount s (closingSaddle G) red (elementarySewnFacetEquiv s c G h b red K) := by
  classical
  have heF (a : ((foam s c).surface red).Component) :
      ((foam s c).partialCutSurface (.refl web) red).toNilPreFoam.eulerChar a = 1 :=
    (((foam s c).surface red).reindexBoundary_eulerChar _ a).trans
      (ThetaPrefoam.diskFacets_eulerChar a)
  have heG (a : ((externalElementary G b).surface red).Component) :
      ((externalElementary G b).partialCutSurface (.refl web) red).toNilPreFoam.eulerChar a = 1 :=
    (((externalElementary G b).surface red).reindexBoundary_eulerChar _ a).trans
      (ThetaPrefoam.diskFacets_eulerChar a)
  have hv := Nat.card_congr (elementaryOriginalDiskFiberEquiv s c G h b red K)
  have hi := Nat.card_congr (Equiv.subtypeEquivRight (fun e =>
    ((elementarySewnFacetEquiv s c G h b red).injective.eq_iff).symm.trans
      (Iff.of_eq (congrArg (fun v => v = elementarySewnFacetEquiv s c G h b red K)
        (elementarySewnFacetEquiv_edge s c G h b red e)))))
  have he' : Sum.elim
      ((foam s c).partialCutSurface (.refl web) red).toNilPreFoam.eulerChar
      ((externalElementary G b).partialCutSurface (.refl web) red).toNilPreFoam.eulerChar =
        fun _ => (1 : ℤ) := funext (Sum.rec heF heG)
  change PartialSewing.facetSum _ _ _ _ _ _ K -
    (PartialSewing.intervalCount _ _ _ _ K : ℤ) = _
  unfold PartialSewing.facetSum PartialSewing.intervalCount
  dsimp only [FacetSurface.toNilPreFoam] at he' ⊢
  rw [he']
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card]
  exact congrArg₂ (fun x y : ℕ => (x : ℤ) - y)
    (hv.trans Nat.card_eq_fintype_card) (hi.trans Nat.card_eq_fintype_card)

/-- Every sewn facet in an arbitrary elementary closure has an actual
remaining binding side (BHPW l.458–487, 514–523, 597–613). -/
theorem elementarySewnBoundaryCount_pos (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool)
    (K : PartialComposition.Facet (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red) :
    0 < PartialComposition.boundaryCount (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red K := by
  obtain ⟨z, hz⟩ := exists_sideDisk s (closingSaddle G) c red
    (elementarySewnFacetEquiv s c G h b red K)
  have ha : PartialComposition.boundary (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red (.inr ⟦Sum.inl (Sum.inl z)⟧) = K := by
    apply (elementarySewnFacetEquiv s c G h b red).injective
    change elementarySewnFacetEquiv s c G h b red
      (PartialComposition.facetClass (foam s c) (externalElementary G b)
        (.refl web) (.refl web) red (.inl ((foam s c).segmentFacet red (.inl z)))) = _
    rw [elementarySewnFacetEquiv_class]
    cases red <;> exact hz
  exact Nat.card_pos_iff.mpr ⟨⟨⟨_, ha⟩⟩, inferInstance⟩

/-- Every sewn cut facet of every arbitrary elementary closure has
proved genus zero. Arbitrary genera of the original closing prefoam
remain in its separately computed boundary-state coefficients
(BHPW (2.10), l.514–523, 728–747, 774). -/
theorem elementarySewnGenus_zero (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) (red : Bool)
    (K : PartialComposition.Facet (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red) :
    (PartialComposition.surface (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red).genus K = 0 := by
  have hχ := elementarySewnEulerChar_eq s c G h b red K
  have hl := sewingIntervalCount_le_originalDiskCount s (closingSaddle G) red
    (elementarySewnFacetEquiv s c G h b red K)
  have hb := elementarySewnBoundaryCount_pos s c G h b red K
  have he := (PartialComposition.compose (foam s c) (externalElementary G b)
    (.refl web) (.refl web)).genus_euler red K
  change PartialComposition.eulerChar (foam s c) (externalElementary G b)
    (.refl web) (.refl web) red K =
    2 - 2 * ((PartialComposition.surface (foam s c) (externalElementary G b)
      (.refl web) (.refl web) red).genus K : ℤ) -
      PartialComposition.boundaryCount (foam s c) (externalElementary G b)
        (.refl web) (.refl web) red K at he
  omega

/-- Transport the independently assigned closing disk basis labels;
these are not defined using the saddle relation (BHPW l.710–747). -/
def closingDecoration (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex) : Fin 3 → Fin 2 :=
  b ∘ (externalDiskFacetEquiv c G h b false).symm

/-- All dots of an arbitrary elementary closing prefoam are retained
on the actual sewn components (BHPW l.458–464, 514–523, 728–747). -/
theorem elementarySewnDots_eq (s c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G)
    (b : (WebCutBoundary.ofPrefoam G).external.BlueIndex)
    (K : PartialComposition.Facet (foam s c) (externalElementary G b)
      (.refl web) (.refl web) false) :
    PartialComposition.dots (foam s c) (externalElementary G b) (.refl web) (.refl web) K =
      sewnDotCount s (closingSaddle G) (closingDecoration c G h b)
        (elementarySewnFacetEquiv s c G h b false K) := by
  classical
  change (∑ v : {v // PartialComposition.facetClass (foam s c) (externalElementary G b)
    (.refl web) (.refl web) false v = K},
      Sum.elim (fun _ => 0) (fun a => (b a).val) v.val) = _
  refine Fintype.sum_equiv (elementaryOriginalDiskFiberEquiv s c G h b false K) _ _ ?_
  rintro ⟨v | v, _⟩
  · rfl
  · change (b v).val = (b ((externalDiskFacetEquiv c G h b false).symm
      (externalDiskFacetEquiv c G h b false v))).val
    exact congrArg (fun v : (G.corners false).Boundary Empty => (b v).val)
      ((externalDiskFacetEquiv c G h b false).symm_apply_apply v).symm

end ExoticS4.Gl2.Blanchet.SignedSaddle
