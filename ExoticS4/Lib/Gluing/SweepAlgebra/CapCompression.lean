module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Width
public import ExoticS4.Lib.Gluing.SweepAlgebra.PolynomialComparison
public import ExoticS4.Lib.Gluing.SweepAlgebra.FractionActions
public import ExoticS4.Lib.Homological.Quotient
public import ExoticS4.Lib.Homological.DGCat.BarFiltration
public import ExoticS4.Lib.Homological.DGCat.BarLengthPage
public import ExoticS4.Lib.Homological.EvenEndNilpotence

/-!
# Cap transport, bar-length filtration compression, and localization preservation

Algebraic cap-transport and compression theory on the two-sided bar complex `DGCat.barTensor M L`
(Paper F Section 5.2, l.3061–3079; Section 5.3, l.3161–3176):

1. **Exhaustive bar-length filtration and associated graded (`F l.3061–3072`).**
   The length-bounded subcomplexes `F_n = DGCat.barSubcomplex M L n` form an increasing exhaustive
   filtration (`⨆ n, F_n = ⊤`) of `barTensor M L`, and the associated graded complex
   `F_n / F_{n-1}` (`barAssociatedGraded M L n`) is canonically chain-isomorphic to the length-`n`
   internal-differential layer `DGCat.barLayer M L n` (the rectangle / product-face complex).
2. **Cohomological filtration lowering from associated-graded agreement (`F l.3065–3079`).**
   For filtered chain endomorphisms `Φ₁, Φ₂` of `barTensor M L` (allowing bidegree shifts such as
   paired sweep insertions) whose induced maps on `H*(F_n / F_{n-1})` agree for every `n`, the
   difference `H*(Φ₁) - H*(Φ₂)` strictly lowers the exhaustive cohomology filtration
   `Im(H*(F_n) → H*(barTensor M L))`, kills level `0`, and is therefore locally nilpotent via
   `LengthFiltration.locallyNilpotent`.
3. **Multivariate polynomial comparison and localization (`F l.3075–3079, 3161–3176`).**
   For any family of pairwise-commuting insertion pairs `(Φ₁,ᵢ, Φ₂,ᵢ)` agreeing on
   associated-graded cohomology, `PolynomialComparison` yields local nilpotence of
   `P(H*(Φ₁)) - P(H*(Φ₂))` for every multivariate polynomial `P`. By `isUnit_unit_sub`,
   pin-denominator invertibility transfers identically between the two insertions with an
   explicit elementwise geometric-series inverse, and by `isLocalizedModule_right_of_left` the
   localized cohomology modules `H*(Bar)[S⁻¹]` agree canonically.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra

open DGCat GComplex

section AssociatedGraded

variable {k : Type} [CommRing k] {C : DGCat k}
variable (M : C.RightModule) (L : C.LeftModule)

/-- The increasing bar-length subcomplex filtration is exhaustive (`⋃_n F_n = ⊤`,
F l.3061–3072). -/
theorem barSubcomplex_iSup_eq_top :
    (⨆ n : ℕ, (DGCat.barSubcomplex M L n).carrier) = ⊤ :=
  eq_top_iff.mpr fun x _ =>
    let ⟨n, hn⟩ := DGCat.barLength_exhaustive M L x
    Submodule.mem_iSup_of_mem n hn

/-- The strictly lower bar-length subcomplex `F_{n-1} ⊆ F_n` (with `F_{-1} = 0`,
F l.3061–3072). -/
def barSubcomplexBelow (n : ℕ) :
    GComplex.Subcomplex (DGCat.barSubcomplex M L n).complex where
  carrier := (DGCat.barLengthBelow M L n).comap (DGCat.barSubcomplex M L n).incl.f
  sgn_mem x hx := by
    have hx' : (DGCat.barSubcomplex M L n).incl.f x ∈ DGCat.barLengthBelow M L n := hx
    change (DGCat.barSubcomplex M L n).incl.f ((DGCat.barSubcomplex M L n).complex.sgn x) ∈
      DGCat.barLengthBelow M L n
    rw [(DGCat.barSubcomplex M L n).incl.sgn_apply]
    cases n with
    | zero =>
      rw [DGCat.barLengthBelow_zero, Submodule.mem_bot] at hx' ⊢
      rw [hx', map_zero]
    | succ n =>
      rw [DGCat.barLengthBelow_succ] at hx' ⊢
      exact DGCat.barLength_sgn M L n hx'
  d_mem x hx := by
    have hx' : (DGCat.barSubcomplex M L n).incl.f x ∈ DGCat.barLengthBelow M L n := hx
    change (DGCat.barSubcomplex M L n).incl.f ((DGCat.barSubcomplex M L n).complex.d x) ∈
      DGCat.barLengthBelow M L n
    rw [(DGCat.barSubcomplex M L n).incl.comm_apply]
    cases n with
    | zero =>
      rw [DGCat.barLengthBelow_zero, Submodule.mem_bot] at hx' ⊢
      rw [hx', map_zero]
    | succ n =>
      rw [DGCat.barLengthBelow_succ] at hx' ⊢
      exact DGCat.barLength_d M L n hx'
  proj_mem p x hx := by
    have hx' : (DGCat.barSubcomplex M L n).incl.f x ∈ DGCat.barLengthBelow M L n := hx
    change (DGCat.barSubcomplex M L n).incl.f ((DGCat.barSubcomplex M L n).complex.proj p x) ∈
      DGCat.barLengthBelow M L n
    rw [(DGCat.barSubcomplex M L n).incl.proj_apply]
    cases n with
    | zero =>
      rw [DGCat.barLengthBelow_zero, Submodule.mem_bot] at hx' ⊢
      rw [hx', map_zero]
    | succ n =>
      rw [DGCat.barLengthBelow_succ] at hx' ⊢
      exact DGCat.barLength_proj M L n p hx'

/-- The `n`-th associated graded complex `F_n / F_{n-1}` of the bar-length filtration
(F l.3061–3072). -/
def barAssociatedGraded (n : ℕ) : GComplex k :=
  (barSubcomplexBelow M L n).quotient

/-- Projection from the associated graded complex `F_n / F_{n-1}` to the length-`n`
internal-differential complex `barLayer M L n` (F l.3061–3072). -/
def barAssociatedGradedToLayer (n : ℕ) :
    GComplex.Hom (barAssociatedGraded M L n) (DGCat.barLayer M L n) where
  f := Submodule.liftQ (barSubcomplexBelow M L n).carrier
    ((DGCat.barLayerProj M L n).comp (DGCat.barSubcomplex M L n).incl.f)
    (fun x hx => DGCat.barLayerProj_below M L n hx)
  comm := by
    refine LinearMap.ext (Submodule.mkQ_surjective _ |>.forall.2 fun x => ?_)
    exact DGCat.barLayerProj_d M L n (x : (DGCat.barSubcomplex M L n).carrier).property
  deg_le h q := by
    rintro _ ⟨x, hx, rfl⟩
    exact DGCat.barLayerProj_mem M L n hx

/-- Inclusion of the length-`n` internal-differential complex `barLayer M L n` into the
associated graded complex `F_n / F_{n-1}` (F l.3061–3072). -/
def barLayerToAssociatedGraded (n : ℕ) :
    GComplex.Hom (DGCat.barLayer M L n) (barAssociatedGraded M L n) where
  f := (barSubcomplexBelow M L n).carrier.mkQ.comp
    ((DGCat.barLayerIncl M L n).codRestrict (DGCat.barSubcomplex M L n).carrier
      (fun y => DGCat.barLayerIncl_mem_length M L le_rfl y))
  comm := by
    refine LinearMap.ext fun y => ?_
    symm
    apply (Submodule.Quotient.eq (barSubcomplexBelow M L n).carrier).mpr
    change (DGCat.barTensor M L).d (DGCat.barLayerIncl M L n y) -
      DGCat.barLayerIncl M L n ((DGCat.barLayer M L n).d y) ∈ DGCat.barLengthBelow M L n
    cases n with
    | zero =>
      simp only [DGCat.barTensor_d_layerIncl_zero, sub_self, zero_mem]
    | succ n =>
      rw [DGCat.barTensor_d_layerIncl_succ, add_sub_cancel_left, DGCat.barLengthBelow_succ]
      exact DGCat.barLayerIncl_mem_length M L le_rfl (DGCat.barOuter M L n y)
  deg_le h q y hy :=
    Submodule.mem_map_of_mem (DGCat.barLayerIncl_mem M L n hy)

/-- `barAssociatedGradedToLayer` and `barLayerToAssociatedGraded` compose to the identity on
`barLayer M L n` (F l.3061–3072). -/
theorem barAssociatedGradedToLayer_comp_layerToAssociatedGraded (n : ℕ) :
    (barAssociatedGradedToLayer M L n).comp (barLayerToAssociatedGraded M L n) =
      GComplex.Hom.id (DGCat.barLayer M L n) := by
  cases h : (barAssociatedGradedToLayer M L n).comp (barLayerToAssociatedGraded M L n)
  have hf : (barAssociatedGradedToLayer M L n).f ∘ₗ (barLayerToAssociatedGraded M L n).f =
      LinearMap.id :=
    LinearMap.ext fun y => DGCat.barLayerProj_incl M L n y
  have h1 : (GComplex.Hom.comp (barAssociatedGradedToLayer M L n)
      (barLayerToAssociatedGraded M L n)).f = LinearMap.id := hf
  rw [h] at h1
  subst h1
  rfl

/-- `barLayerToAssociatedGraded` and `barAssociatedGradedToLayer` compose to the identity on
`F_n / F_{n-1}` (F l.3061–3072). -/
theorem barLayerToAssociatedGraded_comp_associatedGradedToLayer (n : ℕ) :
    (barLayerToAssociatedGraded M L n).comp (barAssociatedGradedToLayer M L n) =
      GComplex.Hom.id (barAssociatedGraded M L n) := by
  cases h : (barLayerToAssociatedGraded M L n).comp (barAssociatedGradedToLayer M L n)
  have hf : (barLayerToAssociatedGraded M L n).f ∘ₗ (barAssociatedGradedToLayer M L n).f =
      LinearMap.id := by
    refine LinearMap.ext (Submodule.mkQ_surjective _ |>.forall.2 fun x => ?_)
    symm
    apply (Submodule.Quotient.eq (barSubcomplexBelow M L n).carrier).mpr
    exact DGCat.barErase_mem M L n (x : (DGCat.barSubcomplex M L n).carrier).property
  have h1 : (GComplex.Hom.comp (barLayerToAssociatedGraded M L n)
      (barAssociatedGradedToLayer M L n)).f = LinearMap.id := hf
  rw [h] at h1
  subst h1
  rfl

/-- Underlying linear equivalence `F_n / F_{n-1} ≃ₗ[k] barLayer M L n` (F l.3061–3072). -/
def barAssociatedGradedEquiv (n : ℕ) :
    (barAssociatedGraded M L n).V ≃ₗ[k] (DGCat.barLayer M L n).V :=
  LinearEquiv.ofLinearMap
    (barAssociatedGradedToLayer M L n).f
    (barLayerToAssociatedGraded M L n).f
    (congrArg GComplex.Hom.f (barAssociatedGradedToLayer_comp_layerToAssociatedGraded M L n))
    (congrArg GComplex.Hom.f (barLayerToAssociatedGraded_comp_associatedGradedToLayer M L n))

/-- Induced cohomology isomorphism `H*(F_n / F_{n-1}) ≃ₗ[k] H*(barLayer M L n)`
identifying the associated graded cohomology with the rectangle/product-face layer cohomology
(F l.3061–3072). -/
def barAssociatedGradedCohomologyEquiv (n : ℕ) :
    (barAssociatedGraded M L n).H ≃ₗ[k] (DGCat.barLayer M L n).H :=
  LinearEquiv.ofLinearMap
    (barAssociatedGradedToLayer M L n).mapH
    (barLayerToAssociatedGraded M L n).mapH
    (LinearMap.ext fun ξ =>
      ((barAssociatedGradedToLayer M L n).mapH_comp
          (barLayerToAssociatedGraded M L n) ξ).symm.trans
        ((congrArg (fun φ => φ.mapH ξ)
            (barAssociatedGradedToLayer_comp_layerToAssociatedGraded M L n)).trans
          (GComplex.Hom.mapH_id _ ξ)))
    (LinearMap.ext fun ξ =>
      ((barLayerToAssociatedGraded M L n).mapH_comp
          (barAssociatedGradedToLayer M L n) ξ).symm.trans
        ((congrArg (fun φ => φ.mapH ξ)
            (barLayerToAssociatedGraded_comp_associatedGradedToLayer M L n)).trans
          (GComplex.Hom.mapH_id _ ξ)))

/-- The bar-length cohomology filtration `barLengthH M L n` equals the image
`Im(H*(F_n) → H*(barTensor M L))` (F l.3065–3072). -/
theorem barLengthH_eq_range_incl (n : ℕ) :
    DGCat.barLengthH M L n = LinearMap.range (DGCat.barSubcomplex M L n).incl.mapH := by
  ext ξ
  constructor
  · rintro ⟨⟨x, hz⟩, hx, rfl⟩
    refine ⟨(DGCat.barSubcomplex M L n).complex.cls ⟨x, hx⟩ (Subtype.ext hz), rfl⟩
  · rintro ⟨η, rfl⟩
    obtain ⟨⟨x, hx⟩, hz, rfl⟩ := GComplex.exists_cls η
    have hzd : (DGCat.barTensor M L).d x = 0 := congrArg Subtype.val hz
    exact ⟨⟨x, hzd⟩, hx, rfl⟩

/-- The exhaustive cohomology filtration `Im(H*(F_n) → H*(barTensor M L))` packaged as a
`SweepAlgebra.LengthFiltration` (F l.3065–3079). -/
def barCohomologyFiltration :
    LengthFiltration (R := k) (DGCat.barTensor M L).H where
  piece n := LinearMap.range (DGCat.barSubcomplex M L n).incl.mapH
  exhaustive ξ :=
    let ⟨n, hn⟩ := DGCat.barLengthH_exhaustive M L ξ
    ⟨n, (barLengthH_eq_range_incl M L n) ▸ hn⟩

theorem barCohomologyFiltration_piece_eq (n : ℕ) :
    (barCohomologyFiltration M L).piece n = DGCat.barLengthH M L n :=
  (barLengthH_eq_range_incl M L n).symm

end AssociatedGraded

section FilteredEndomorphisms

variable {k : Type} [CommRing k] {C : DGCat k}
variable {M : C.RightModule} {L : C.LeftModule}

/-- A chain endomorphism of the two-sided bar complex `barTensor M L` preserving the bar-length
filtration `F_n`. No bidegree-zero restriction is imposed, so shifted sweep insertions and their
sums are included (F l.2472–2484, 3061–3079). -/
structure FilteredBarEnd (M : C.RightModule) (L : C.LeftModule) where
  /-- The underlying `k`-linear endomorphism of `barTensor M L`. -/
  toFun : Module.End k (DGCat.barTensor M L).V
  /-- Commutation with the total bar differential. -/
  comm : ∀ x, toFun ((DGCat.barTensor M L).d x) = (DGCat.barTensor M L).d (toFun x)
  /-- Preservation of the bar-length filtration `F_n`. -/
  preservesLength : DGCat.PreservesLengthLinear M L toFun

namespace FilteredBarEnd

/-- Every bidegree-zero filtered chain endomorphism is a `FilteredBarEnd`. -/
def ofHom (φ : GComplex.Hom (DGCat.barTensor M L) (DGCat.barTensor M L))
    (h : DGCat.PreservesLength M L φ) : FilteredBarEnd M L where
  toFun := φ.f
  comm := φ.comm_apply
  preservesLength := h

/-- Every even operator preserving bar length is a `FilteredBarEnd`. -/
def ofEvenEnd (f : Module.End k (DGCat.barTensor M L).V)
    (hf : f ∈ GComplex.evenEnds (DGCat.barTensor M L))
    (h : DGCat.PreservesLengthLinear M L f) : FilteredBarEnd M L where
  toFun := f
  comm := GComplex.evenEnds_d hf
  preservesLength := h

/-- The difference of two filtered bar endomorphisms. -/
def sub (Φ₁ Φ₂ : FilteredBarEnd M L) : FilteredBarEnd M L where
  toFun := Φ₁.toFun - Φ₂.toFun
  comm x := by
    simp only [LinearMap.sub_apply, map_sub, Φ₁.comm, Φ₂.comm]
  preservesLength n x hx := by
    simpa only [LinearMap.sub_apply] using
      sub_mem (Φ₁.preservesLength n x hx) (Φ₂.preservesLength n x hx)

/-- The induced endomorphism on total bar cohomology `H*(barTensor M L)`. -/
def mapH (Φ : FilteredBarEnd M L) : Module.End k (DGCat.barTensor M L).H :=
  GComplex.mapTotalH Φ.toFun Φ.comm

theorem mapH_cls (Φ : FilteredBarEnd M L) (x : (DGCat.barTensor M L).V)
    (hx : (DGCat.barTensor M L).d x = 0) :
    Φ.mapH ((DGCat.barTensor M L).cls x hx) =
      (DGCat.barTensor M L).cls (Φ.toFun x)
        (GComplex.map_closed_of_comm Φ.toFun Φ.comm hx) :=
  rfl

theorem sub_mapH (Φ₁ Φ₂ : FilteredBarEnd M L) :
    (Φ₁.sub Φ₂).mapH = Φ₁.mapH - Φ₂.mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  exact (Submodule.mkQ
    ((DGCat.barTensor M L).coboundaries.comap (DGCat.barTensor M L).cocycles.subtype)).map_sub
    ⟨Φ₁.toFun x, GComplex.map_closed_of_comm Φ₁.toFun Φ₁.comm hx⟩
    ⟨Φ₂.toFun x, GComplex.map_closed_of_comm Φ₂.toFun Φ₂.comm hx⟩

/-- Restriction of a filtered bar endomorphism to the `n`-th subcomplex `F_n`. -/
def onSubcomplex (Φ : FilteredBarEnd M L) (n : ℕ) :
    Module.End k (DGCat.barSubcomplex M L n).complex.V :=
  Φ.toFun.restrict (fun x hx => Φ.preservesLength n x hx)

theorem onSubcomplex_comm (Φ : FilteredBarEnd M L) (n : ℕ)
    (x : (DGCat.barSubcomplex M L n).complex.V) :
    Φ.onSubcomplex n ((DGCat.barSubcomplex M L n).complex.d x) =
      (DGCat.barSubcomplex M L n).complex.d (Φ.onSubcomplex n x) :=
  Subtype.ext (Φ.comm x.val)

theorem onSubcomplex_below (Φ : FilteredBarEnd M L) (n : ℕ)
    {x : (DGCat.barSubcomplex M L n).complex.V}
    (hx : x ∈ (barSubcomplexBelow M L n).carrier) :
    Φ.onSubcomplex n x ∈ (barSubcomplexBelow M L n).carrier :=
  Φ.preservesLength.below M L n hx

/-- The induced endomorphism on the associated graded complex `F_n / F_{n-1}` (F l.3065–3072). -/
def onAssociatedGraded (Φ : FilteredBarEnd M L) (n : ℕ) :
    Module.End k (barAssociatedGraded M L n).V :=
  (barSubcomplexBelow M L n).carrier.mapQ (barSubcomplexBelow M L n).carrier
    (Φ.onSubcomplex n) (fun _ hx => Φ.onSubcomplex_below n hx)

theorem onAssociatedGraded_comm (Φ : FilteredBarEnd M L) (n : ℕ)
    (x : (barAssociatedGraded M L n).V) :
    Φ.onAssociatedGraded n ((barAssociatedGraded M L n).d x) =
      (barAssociatedGraded M L n).d (Φ.onAssociatedGraded n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact congrArg (barSubcomplexBelow M L n).carrier.mkQ (Φ.onSubcomplex_comm n x)

/-- The induced endomorphism on associated graded cohomology `H*(F_n / F_{n-1})`
(F l.3065–3072). -/
def associatedGradedMapH (Φ : FilteredBarEnd M L) (n : ℕ) :
    Module.End k (barAssociatedGraded M L n).H :=
  GComplex.mapTotalH (Φ.onAssociatedGraded n) (Φ.onAssociatedGraded_comm n)

theorem sub_onAssociatedGraded (Φ₁ Φ₂ : FilteredBarEnd M L) (n : ℕ) :
    (Φ₁.sub Φ₂).onAssociatedGraded n =
      Φ₁.onAssociatedGraded n - Φ₂.onAssociatedGraded n := by
  refine LinearMap.ext (Submodule.mkQ_surjective _ |>.forall.2 fun x => ?_)
  exact ((barSubcomplexBelow M L n).carrier.mkQ.map_sub
    (Φ₁.onSubcomplex n x) (Φ₂.onSubcomplex n x))

theorem sub_associatedGradedMapH (Φ₁ Φ₂ : FilteredBarEnd M L) (n : ℕ) :
    (Φ₁.sub Φ₂).associatedGradedMapH n =
      Φ₁.associatedGradedMapH n - Φ₂.associatedGradedMapH n := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  have hsub : (Φ₁.sub Φ₂).onAssociatedGraded n x =
      Φ₁.onAssociatedGraded n x - Φ₂.onAssociatedGraded n x :=
    LinearMap.congr_fun (sub_onAssociatedGraded Φ₁ Φ₂ n) x
  exact (GComplex.cls_congr _ _ _ hsub).trans
    ((Submodule.mkQ ((barAssociatedGraded M L n).coboundaries.comap
        (barAssociatedGraded M L n).cocycles.subtype)).map_sub
      ⟨Φ₁.onAssociatedGraded n x,
        GComplex.map_closed_of_comm _ (Φ₁.onAssociatedGraded_comm n) hx⟩
      ⟨Φ₂.onAssociatedGraded n x,
        GComplex.map_closed_of_comm _ (Φ₂.onAssociatedGraded_comm n) hx⟩)

/-- Under `F_n / F_{n-1} ≃ barLayer M L n`, the associated graded action of `Φ` is the diagonal
component `barTopLinear M L Φ.toFun n` (F l.3065–3072). -/
theorem associatedGradedToLayer_onAssociatedGraded (Φ : FilteredBarEnd M L) (n : ℕ)
    (x : (barAssociatedGraded M L n).V) :
    (barAssociatedGradedToLayer M L n).f (Φ.onAssociatedGraded n x) =
      DGCat.barTopLinear M L Φ.toFun n ((barAssociatedGradedToLayer M L n).f x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    exact DGCat.barLayerProj_mapLinear M L Φ.toFun Φ.preservesLength n
      (x : (DGCat.barSubcomplex M L n).carrier).property

/-- Under `H*(F_n / F_{n-1}) ≃ H*(barLayer M L n)`, the associated graded cohomology action of `Φ`
corresponds to `barPageOneMap` on the length-`n` layer (F l.3065–3072). -/
theorem associatedGradedCohomologyEquiv_mapH (Φ : FilteredBarEnd M L) (n : ℕ)
    (ξ : (barAssociatedGraded M L n).H) :
    barAssociatedGradedCohomologyEquiv M L n (Φ.associatedGradedMapH n ξ) =
      DGCat.barPageOneMap M L Φ.toFun Φ.preservesLength Φ.comm n
        (barAssociatedGradedCohomologyEquiv M L n ξ) := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  exact GComplex.cls_congr _ _ _ (Φ.associatedGradedToLayer_onAssociatedGraded n x)

/-- Two filtered endomorphisms agree on `H*(F_n / F_{n-1})` if and only if they agree on
`H*(barLayer M L n)` (F l.3065–3072). -/
theorem associatedGradedMapH_eq_iff_barPageOneMap (Φ₁ Φ₂ : FilteredBarEnd M L) (n : ℕ) :
    Φ₁.associatedGradedMapH n = Φ₂.associatedGradedMapH n ↔
      DGCat.barPageOneMap M L Φ₁.toFun Φ₁.preservesLength Φ₁.comm n =
        DGCat.barPageOneMap M L Φ₂.toFun Φ₂.preservesLength Φ₂.comm n := by
  constructor
  · intro h
    refine LinearMap.ext fun η => ?_
    obtain ⟨ξ, rfl⟩ := (barAssociatedGradedCohomologyEquiv M L n).surjective η
    rw [← Φ₁.associatedGradedCohomologyEquiv_mapH n ξ,
      ← Φ₂.associatedGradedCohomologyEquiv_mapH n ξ, h]
  · intro h
    refine LinearMap.ext fun ξ => (barAssociatedGradedCohomologyEquiv M L n).injective ?_
    rw [Φ₁.associatedGradedCohomologyEquiv_mapH n ξ,
      Φ₂.associatedGradedCohomologyEquiv_mapH n ξ, h]

/-- If the associated graded difference `gr_n(Φ₁) - gr_n(Φ₂)` is chain-nullhomotopic, then `Φ₁`
and `Φ₂` induce the same map on `H*(F_n / F_{n-1})` (F l.3065–3072). -/
theorem associatedGradedMapH_eq_of_nullHomotopy (Φ₁ Φ₂ : FilteredBarEnd M L) (n : ℕ)
    (h : Module.End k (barAssociatedGraded M L n).V)
    (hh : ∀ x, (barAssociatedGraded M L n).d (h x) + h ((barAssociatedGraded M L n).d x) =
      (Φ₁.sub Φ₂).onAssociatedGraded n x) :
    Φ₁.associatedGradedMapH n = Φ₂.associatedGradedMapH n := by
  apply sub_eq_zero.mp
  rw [← sub_associatedGradedMapH]
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rw [associatedGradedMapH, GComplex.mapTotalH_cls, LinearMap.zero_apply,
    GComplex.cls_eq_zero_iff_exists]
  exact ⟨h x, by simpa only [hx, map_zero, add_zero] using hh x⟩

/-- If the layer difference `barTopLinear(Φ₁) - barTopLinear(Φ₂)` is chain-nullhomotopic on
`barLayer M L n`, then `Φ₁` and `Φ₂` agree on `H*(F_n / F_{n-1})` (F l.3065–3072). -/
theorem associatedGradedMapH_eq_of_layer_nullHomotopy (Φ₁ Φ₂ : FilteredBarEnd M L) (n : ℕ)
    (h : Module.End k (DGCat.barLayer M L n).V)
    (hh : ∀ x, (DGCat.barLayer M L n).d (h x) + h ((DGCat.barLayer M L n).d x) =
      DGCat.barTopLinear M L Φ₁.toFun n x - DGCat.barTopLinear M L Φ₂.toFun n x) :
    Φ₁.associatedGradedMapH n = Φ₂.associatedGradedMapH n := by
  rw [associatedGradedMapH_eq_iff_barPageOneMap]
  refine LinearMap.ext fun ξ => sub_eq_zero.mp ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  change (DGCat.barLayer M L n).cls (DGCat.barTopLinear M L Φ₁.toFun n x) _ -
      (DGCat.barLayer M L n).cls (DGCat.barTopLinear M L Φ₂.toFun n x) _ = 0
  have hsub : (DGCat.barLayer M L n).cls (DGCat.barTopLinear M L Φ₁.toFun n x)
        (GComplex.map_closed_of_comm _ (DGCat.barTopLinear_d M L Φ₁.toFun Φ₁.preservesLength
          Φ₁.comm n) hx) -
      (DGCat.barLayer M L n).cls (DGCat.barTopLinear M L Φ₂.toFun n x)
        (GComplex.map_closed_of_comm _ (DGCat.barTopLinear_d M L Φ₂.toFun Φ₂.preservesLength
          Φ₂.comm n) hx) =
      (DGCat.barLayer M L n).cls
        (DGCat.barTopLinear M L Φ₁.toFun n x - DGCat.barTopLinear M L Φ₂.toFun n x)
        (by
          rw [map_sub,
            GComplex.map_closed_of_comm _ (DGCat.barTopLinear_d M L Φ₁.toFun Φ₁.preservesLength
              Φ₁.comm n) hx,
            GComplex.map_closed_of_comm _ (DGCat.barTopLinear_d M L Φ₂.toFun Φ₂.preservesLength
              Φ₂.comm n) hx, sub_self]) :=
    ((Submodule.mkQ ((DGCat.barLayer M L n).coboundaries.comap
      (DGCat.barLayer M L n).cocycles.subtype)).map_sub _ _).symm
  rw [hsub, GComplex.cls_eq_zero_iff_exists]
  exact ⟨h x, by simpa only [hx, map_zero, add_zero] using hh x⟩

/-- **Cohomological filtration lowering** (`F l.3065–3079`): a filtered bar endomorphism whose
induced map on `H*(F_n / F_{n-1})` vanishes sends level `n` of `Im(H*(F_n) → H*(Bar))` into
strictly lower bar length. -/
theorem mapH_mem_below_of_associatedGraded_zero (Φ : FilteredBarEnd M L) (n : ℕ)
    (hgr : Φ.associatedGradedMapH n = 0) {ξ : (DGCat.barTensor M L).H}
    (hξ : ξ ∈ (barCohomologyFiltration M L).piece n) :
    Φ.mapH ξ ∈ DGCat.barLengthBelowH M L n := by
  rw [barCohomologyFiltration_piece_eq] at hξ
  obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
  have hpage : DGCat.barPageOneMap M L Φ.toFun Φ.preservesLength Φ.comm n = 0 := by
    refine LinearMap.ext fun η => ?_
    obtain ⟨ζ, rfl⟩ := (barAssociatedGradedCohomologyEquiv M L n).surjective η
    rw [← Φ.associatedGradedCohomologyEquiv_mapH n ζ, hgr, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]
  have htopx := DGCat.barLayerProj_closed M L n hx hz
  have hzero : (DGCat.barLayer M L n).cls (DGCat.barLayerProj M L n (Φ.toFun x))
      (DGCat.barLayerProj_closed M L n (Φ.preservesLength n x hx)
        (GComplex.map_closed_of_comm Φ.toFun Φ.comm hz)) = 0 := by
    have hcls : DGCat.barPageOneMap M L Φ.toFun Φ.preservesLength Φ.comm n
        ((DGCat.barLayer M L n).cls (DGCat.barLayerProj M L n x) htopx) =
        (DGCat.barLayer M L n).cls (DGCat.barLayerProj M L n (Φ.toFun x))
          (DGCat.barLayerProj_closed M L n (Φ.preservesLength n x hx)
            (GComplex.map_closed_of_comm Φ.toFun Φ.comm hz)) :=
      GComplex.cls_congr _ _ _
        (DGCat.barLayerProj_mapLinear M L Φ.toFun Φ.preservesLength n hx).symm
    exact hcls.symm.trans (by rw [hpage, LinearMap.zero_apply])
  exact DGCat.barClass_mem_below_of_top_zero M L n (Φ.preservesLength n x hx)
    (GComplex.map_closed_of_comm Φ.toFun Φ.comm hz) hzero

/-- At level `0`, a filtered difference agreeing on `H*(F_0)` kills `Im(H*(F_0) → H*(Bar))`
(F l.3065–3079). -/
theorem mapH_sub_kills_piece_zero (Φ₁ Φ₂ : FilteredBarEnd M L)
    (hgr : Φ₁.associatedGradedMapH 0 = Φ₂.associatedGradedMapH 0)
    {ξ : (DGCat.barTensor M L).H} (hξ : ξ ∈ (barCohomologyFiltration M L).piece 0) :
    (Φ₁.mapH - Φ₂.mapH) ξ = 0 := by
  have h0 : (Φ₁.sub Φ₂).associatedGradedMapH 0 = 0 := by
    rw [sub_associatedGradedMapH, hgr, sub_self]
  have hmem := (Φ₁.sub Φ₂).mapH_mem_below_of_associatedGraded_zero 0 h0 hξ
  rw [DGCat.barLengthBelowH_zero, Submodule.mem_bot, sub_mapH] at hmem
  exact hmem

/-- At level `n + 1`, a filtered difference agreeing on `H*(F_{n+1} / F_n)` lowers
`Im(H*(F_{n+1}) → H*(Bar))` into `Im(H*(F_n) → H*(Bar))` (F l.3065–3079). -/
theorem mapH_sub_lowers_piece (Φ₁ Φ₂ : FilteredBarEnd M L) (n : ℕ)
    (hgr : Φ₁.associatedGradedMapH (n + 1) = Φ₂.associatedGradedMapH (n + 1))
    {ξ : (DGCat.barTensor M L).H} (hξ : ξ ∈ (barCohomologyFiltration M L).piece (n + 1)) :
    (Φ₁.mapH - Φ₂.mapH) ξ ∈ (barCohomologyFiltration M L).piece n := by
  have h0 : (Φ₁.sub Φ₂).associatedGradedMapH (n + 1) = 0 := by
    rw [sub_associatedGradedMapH, hgr, sub_self]
  have hmem := (Φ₁.sub Φ₂).mapH_mem_below_of_associatedGraded_zero (n + 1) h0 hξ
  rw [DGCat.barLengthBelowH_succ, sub_mapH, ← barCohomologyFiltration_piece_eq] at hmem
  exact hmem

/-- Every class in level `n` of `Im(H*(F_n) → H*(Bar))` is killed by `(H*(Φ₁) - H*(Φ₂))^(n+1)`
(F l.3069–3079). -/
theorem mapH_sub_pow_kills (Φ₁ Φ₂ : FilteredBarEnd M L)
    (hgr : ∀ n, Φ₁.associatedGradedMapH n = Φ₂.associatedGradedMapH n)
    (n : ℕ) {ξ : (DGCat.barTensor M L).H} (hξ : ξ ∈ (barCohomologyFiltration M L).piece n) :
    ((Φ₁.mapH - Φ₂.mapH) ^ (n + 1)) ξ = 0 :=
  (barCohomologyFiltration M L).pow_kills (Φ₁.mapH - Φ₂.mapH)
    (fun _ hx => mapH_sub_kills_piece_zero Φ₁ Φ₂ (hgr 0) hx)
    (fun m _ hx => mapH_sub_lowers_piece Φ₁ Φ₂ m (hgr (m + 1)) hx) n ξ hξ

/-- **Cap transport / compression local nilpotence** (`F l.3065–3079`): two filtered endomorphisms
of `barTensor M L` that agree on the cohomology of every associated graded piece `F_n / F_{n-1}`
have a locally nilpotent difference on `H*(barTensor M L)`, deduced via
`LengthFiltration.locallyNilpotent`. -/
theorem mapH_sub_locallyNilpotent (Φ₁ Φ₂ : FilteredBarEnd M L)
    (hgr : ∀ n, Φ₁.associatedGradedMapH n = Φ₂.associatedGradedMapH n) :
    ∀ ξ : (DGCat.barTensor M L).H, ∃ N : ℕ, ((Φ₁.mapH - Φ₂.mapH) ^ N) ξ = 0 :=
  (barCohomologyFiltration M L).locallyNilpotent (Φ₁.mapH - Φ₂.mapH)
    (fun _ hx => mapH_sub_kills_piece_zero Φ₁ Φ₂ (hgr 0) hx)
    (fun m _ hx => mapH_sub_lowers_piece Φ₁ Φ₂ m (hgr (m + 1)) hx)

/-- Nullhomotopic associated-graded differences yield local nilpotence on `H*(barTensor M L)`
(F l.3065–3079). -/
theorem mapH_sub_locallyNilpotent_of_nullHomotopy (Φ₁ Φ₂ : FilteredBarEnd M L)
    (h : ∀ n, Module.End k (barAssociatedGraded M L n).V)
    (hh : ∀ n x, (barAssociatedGraded M L n).d (h n x) +
      h n ((barAssociatedGraded M L n).d x) = (Φ₁.sub Φ₂).onAssociatedGraded n x) :
    ∀ ξ : (DGCat.barTensor M L).H, ∃ N : ℕ, ((Φ₁.mapH - Φ₂.mapH) ^ N) ξ = 0 :=
  mapH_sub_locallyNilpotent Φ₁ Φ₂
    (fun n => associatedGradedMapH_eq_of_nullHomotopy Φ₁ Φ₂ n (h n) (hh n))

end FilteredBarEnd

end FilteredEndomorphisms

section PolynomialAndLocalization

variable {k : Type} [CommRing k] {C : DGCat k}
variable {M : C.RightModule} {L : C.LeftModule}

theorem commute_adjoin_right {A : Type*} [Ring A] [Algebra k A]
    {s : Set A} {a : A} (ha : ∀ y ∈ s, Commute a y) {b : A}
    (hb : b ∈ Algebra.adjoin k s) : Commute a b := by
  induction hb using Algebra.adjoin_induction with
  | mem y hy => exact ha y hy
  | algebraMap r => exact (Algebra.commutes r a).symm
  | add x y _ _ hx hy => exact hx.add_right hy
  | mul x y _ _ hx hy => exact hx.mul_right hy

theorem commute_adjoin {A : Type*} [Ring A] [Algebra k A]
    {s : Set A} (hs : ∀ x ∈ s, ∀ y ∈ s, Commute x y)
    {a b : A} (ha : a ∈ Algebra.adjoin k s) (hb : b ∈ Algebra.adjoin k s) :
    Commute a b :=
  commute_adjoin_right (fun y hy => (commute_adjoin_right (fun x hx => hs y hy x hx) ha).symm) hb

/-- The `k`-subalgebra of `End_k(H*(barTensor M L))` generated by two families of filtered bar
insertions (F l.3075–3079, 3161–3176). -/
def insertionSubalgebra {ι : Type*} (Φ₁ Φ₂ : ι → FilteredBarEnd M L) :
    Subalgebra k (Module.End k (DGCat.barTensor M L).H) :=
  Algebra.adjoin k (Set.range (fun i => (Φ₁ i).mapH) ∪ Set.range (fun i => (Φ₂ i).mapH))

/-- Pairwise commutation of two insertion families on `H*(barTensor M L)`. -/
def PairwiseCommuting {ι : Type*} (Φ₁ Φ₂ : ι → FilteredBarEnd M L) : Prop :=
  (∀ i j, Commute (Φ₁ i).mapH (Φ₁ j).mapH) ∧
  (∀ i j, Commute (Φ₂ i).mapH (Φ₂ j).mapH) ∧
  (∀ i j, Commute (Φ₁ i).mapH (Φ₂ j).mapH)

/-- The commutative `k`-algebra generated by two pairwise-commuting families of filtered bar
insertions on `H*(barTensor M L)` (F l.3075–3079, 3161–3176). -/
structure InsertionAlg {ι : Type*} (Φ₁ Φ₂ : ι → FilteredBarEnd M L)
    (hcomm : PairwiseCommuting Φ₁ Φ₂) where
  /-- The underlying element of `insertionSubalgebra Φ₁ Φ₂`. -/
  toSub : insertionSubalgebra Φ₁ Φ₂

namespace InsertionAlg

variable {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L} {hcomm : PairwiseCommuting Φ₁ Φ₂}

@[ext]
theorem ext {a b : InsertionAlg Φ₁ Φ₂ hcomm} (h : a.toSub = b.toSub) : a = b := by
  cases a; cases b; cases h; rfl

instance : CommRing (InsertionAlg Φ₁ Φ₂ hcomm) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.toSub + b.toSub⟩
  neg a := ⟨-a.toSub⟩
  sub a b := ⟨a.toSub - b.toSub⟩
  mul a b := ⟨a.toSub * b.toSub⟩
  nsmul n a := ⟨n • a.toSub⟩
  zsmul z a := ⟨z • a.toSub⟩
  npow n a := ⟨a.toSub ^ n⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  add_comm a b := ext (add_comm _ _)
  nsmul_zero a := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  zsmul_zero' a := ext (zero_zsmul _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.toSub)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.toSub)
  neg_add_cancel a := ext (neg_add_cancel _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  mul_assoc a b c := ext (mul_assoc _ _ _)
  one_mul a := ext (one_mul _)
  mul_one a := ext (mul_one _)
  zero_mul a := ext (zero_mul _)
  mul_zero a := ext (mul_zero _)
  left_distrib a b c := ext (left_distrib _ _ _)
  right_distrib a b c := ext (right_distrib _ _ _)
  npow_zero a := ext (pow_zero _)
  npow_succ n a := ext (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)
  mul_comm a b := ext (Subtype.ext (commute_adjoin (by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact hcomm.1 i j
    · exact hcomm.2.2 i j
    · exact (hcomm.2.2 j i).symm
    · exact hcomm.2.1 i j) a.toSub.property b.toSub.property))

/-- Inclusion of `InsertionAlg` into `End_k(H*(barTensor M L))` as a ring homomorphism. -/
def toEndRingHom : InsertionAlg Φ₁ Φ₂ hcomm →+* Module.End k (DGCat.barTensor M L).H where
  toFun a := a.toSub.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Algebra k (InsertionAlg Φ₁ Φ₂ hcomm) where
  smul r a := ⟨r • a.toSub⟩
  algebraMap :=
    { toFun := fun r => ⟨algebraMap k (insertionSubalgebra Φ₁ Φ₂) r⟩
      map_one' := ext (map_one _)
      map_mul' := fun _ _ => ext (map_mul _ _ _)
      map_zero' := ext (map_zero _)
      map_add' := fun _ _ => ext (map_add _ _ _) }
  commutes' _ _ := mul_comm _ _
  smul_def' r a := ext (Algebra.smul_def r a.toSub)

/-- Inclusion of `InsertionAlg` into `End_k(H*(barTensor M L))` as a `k`-algebra homomorphism. -/
def toEndAlgHom : InsertionAlg Φ₁ Φ₂ hcomm →ₐ[k] Module.End k (DGCat.barTensor M L).H where
  toRingHom := toEndRingHom
  commutes' _ := rfl

instance : Module (InsertionAlg Φ₁ Φ₂ hcomm) (DGCat.barTensor M L).H where
  smul a ξ := a.toSub.val ξ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero a := map_zero a.toSub.val
  smul_add a x y := map_add a.toSub.val x y
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

theorem smul_def (a : InsertionAlg Φ₁ Φ₂ hcomm) (ξ : (DGCat.barTensor M L).H) :
    a • ξ = a.toSub.val ξ :=
  rfl

theorem pow_smul_eq (a : InsertionAlg Φ₁ Φ₂ hcomm) (n : ℕ) (ξ : (DGCat.barTensor M L).H) :
    a ^ n • ξ = (a.toSub.val ^ n) ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, pow_succ', mul_apply_eq_comp, ih]
    rfl

end InsertionAlg

/-- First insertion generator inside `InsertionAlg Φ₁ Φ₂ hcomm`. -/
def insertionLeftGen {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) (i : ι) : InsertionAlg Φ₁ Φ₂ hcomm :=
  ⟨⟨(Φ₁ i).mapH, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩⟩

/-- Second insertion generator inside `InsertionAlg Φ₁ Φ₂ hcomm`. -/
def insertionRightGen {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) (i : ι) : InsertionAlg Φ₁ Φ₂ hcomm :=
  ⟨⟨(Φ₂ i).mapH, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩⟩

/-- Evaluation of multivariate polynomials at the first insertion family inside the commutative
insertion algebra (F l.3075–3079, 3161–3176). -/
def evalInsertionLeft {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) :
    MvPolynomial ι k →ₐ[k] InsertionAlg Φ₁ Φ₂ hcomm :=
  MvPolynomial.aeval (insertionLeftGen hcomm)

/-- Evaluation of multivariate polynomials at the second insertion family inside the commutative
insertion algebra (F l.3075–3079, 3161–3176). -/
def evalInsertionRight {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) :
    MvPolynomial ι k →ₐ[k] InsertionAlg Φ₁ Φ₂ hcomm :=
  MvPolynomial.aeval (insertionRightGen hcomm)

/-- Evaluation of multivariate polynomials at the first insertion family in
`End_k(H*(barTensor M L))` (F l.3075–3079, 3161–3176). -/
def evalBarEndLeft {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) :
    MvPolynomial ι k →ₐ[k] Module.End k (DGCat.barTensor M L).H :=
  InsertionAlg.toEndAlgHom.comp (evalInsertionLeft hcomm)

/-- Evaluation of multivariate polynomials at the second insertion family in
`End_k(H*(barTensor M L))` (F l.3075–3079, 3161–3176). -/
def evalBarEndRight {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) :
    MvPolynomial ι k →ₐ[k] Module.End k (DGCat.barTensor M L).H :=
  InsertionAlg.toEndAlgHom.comp (evalInsertionRight hcomm)

@[simp] theorem evalBarEndLeft_X {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) (i : ι) :
    evalBarEndLeft hcomm (MvPolynomial.X i) = (Φ₁ i).mapH := by
  simp [evalBarEndLeft, evalInsertionLeft, InsertionAlg.toEndAlgHom, InsertionAlg.toEndRingHom,
    insertionLeftGen]

@[simp] theorem evalBarEndRight_X {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) (i : ι) :
    evalBarEndRight hcomm (MvPolynomial.X i) = (Φ₂ i).mapH := by
  simp [evalBarEndRight, evalInsertionRight, InsertionAlg.toEndAlgHom, InsertionAlg.toEndRingHom,
    insertionRightGen]

theorem commute_evalBarEnd {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂) (p q : MvPolynomial ι k) :
    Commute (evalBarEndLeft hcomm p) (evalBarEndRight hcomm q) :=
  (Commute.all (evalInsertionLeft hcomm p) (evalInsertionRight hcomm q)).map
    InsertionAlg.toEndAlgHom

/-- **Multivariate polynomial comparison on bar cohomology** (`F l.3075–3079, 3165–3172`):
if pairwise-commuting filtered insertions `(Φ₁,ᵢ, Φ₂,ᵢ)` agree on associated-graded cohomology
`H*(F_n / F_{n-1})`, then for every multivariate polynomial `p`, the difference
`p(H*(Φ₁)) - p(H*(Φ₂))` acts locally nilpotently on `H*(barTensor M L)`. -/
theorem evalBarEnd_sub_locallyNilpotent {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (hgr : ∀ i n, (Φ₁ i).associatedGradedMapH n = (Φ₂ i).associatedGradedMapH n)
    (p : MvPolynomial ι k) :
    ∀ ξ : (DGCat.barTensor M L).H,
      ∃ N : ℕ, ((evalBarEndLeft hcomm p - evalBarEndRight hcomm p) ^ N) ξ = 0 := by
  have hgen : ∀ i, insertionLeftGen hcomm i - insertionRightGen hcomm i ∈
      nilScalarIdeal (InsertionAlg Φ₁ Φ₂ hcomm) (DGCat.barTensor M L).H := by
    intro i ξ
    obtain ⟨N, hN⟩ := FilteredBarEnd.mapH_sub_locallyNilpotent (Φ₁ i) (Φ₂ i) (hgr i) ξ
    refine ⟨N, ?_⟩
    rw [← map_pow, Module.algebraMap_end_apply, InsertionAlg.pow_smul_eq]
    exact hN
  have hpoly := polynomial_difference_locallyNilpotent (InsertionAlg Φ₁ Φ₂ hcomm)
    (DGCat.barTensor M L).H (insertionLeftGen hcomm) (insertionRightGen hcomm) hgen
    (MvPolynomial.map (algebraMap k (InsertionAlg Φ₁ Φ₂ hcomm)) p)
  have hevL : MvPolynomial.eval (insertionLeftGen hcomm)
      (MvPolynomial.map (algebraMap k (InsertionAlg Φ₁ Φ₂ hcomm)) p) =
      evalInsertionLeft hcomm p := by
    rw [MvPolynomial.eval_map]; rfl
  have hevR : MvPolynomial.eval (insertionRightGen hcomm)
      (MvPolynomial.map (algebraMap k (InsertionAlg Φ₁ Φ₂ hcomm)) p) =
      evalInsertionRight hcomm p := by
    rw [MvPolynomial.eval_map]; rfl
  rw [hevL, hevR] at hpoly
  intro ξ
  obtain ⟨N, hN⟩ := hpoly ξ
  refine ⟨N, ?_⟩
  rw [← map_pow, Module.algebraMap_end_apply, InsertionAlg.pow_smul_eq] at hN
  exact hN

/-- **Pin-denominator invertibility transfer** (`F l.3161–3176`): `p(H*(Φ₁))` is a unit in
`End_k(H*(barTensor M L))` if and only if `p(H*(Φ₂))` is a unit, via `isUnit_unit_sub`. -/
theorem isUnit_evalBarEndLeft_iff_right {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (hgr : ∀ i n, (Φ₁ i).associatedGradedMapH n = (Φ₂ i).associatedGradedMapH n)
    (p : MvPolynomial ι k) :
    IsUnit (evalBarEndLeft hcomm p) ↔ IsUnit (evalBarEndRight hcomm p) := by
  constructor
  · intro hu
    have hN := evalBarEnd_sub_locallyNilpotent hcomm hgr p
    have hc : Commute (hu.unit : Module.End k (DGCat.barTensor M L).H)
        (evalBarEndLeft hcomm p - evalBarEndRight hcomm p) := by
      rw [IsUnit.unit_spec]
      exact (Commute.refl _).sub_right (commute_evalBarEnd hcomm p p)
    simpa only [IsUnit.unit_spec, sub_sub_cancel] using
      isUnit_unit_sub hu.unit (evalBarEndLeft hcomm p - evalBarEndRight hcomm p) hc hN
  · intro hu
    have hN : ∀ ξ : (DGCat.barTensor M L).H,
        ∃ N : ℕ, ((evalBarEndRight hcomm p - evalBarEndLeft hcomm p) ^ N) ξ = 0 := by
      intro ξ
      obtain ⟨N, hN⟩ := evalBarEnd_sub_locallyNilpotent hcomm hgr p ξ
      refine ⟨N, ?_⟩
      have hneg : evalBarEndRight hcomm p - evalBarEndLeft hcomm p =
          -(evalBarEndLeft hcomm p - evalBarEndRight hcomm p) := by abel
      rw [hneg, neg_pow, mul_apply_eq_comp, hN, map_zero]
    have hc : Commute (hu.unit : Module.End k (DGCat.barTensor M L).H)
        (evalBarEndRight hcomm p - evalBarEndLeft hcomm p) := by
      rw [IsUnit.unit_spec]
      exact (Commute.refl _).sub_right (commute_evalBarEnd hcomm p p).symm
    simpa only [IsUnit.unit_spec, sub_sub_cancel] using
      isUnit_unit_sub hu.unit (evalBarEndRight hcomm p - evalBarEndLeft hcomm p) hc hN

/-- **Explicit geometric-series inverse** (`F l.3173–3176`): if `u` is the unit `p(H*(Φ₁))` and
`v` is the unit `p(H*(Φ₂))`, then on any class `ξ` killed by `(u⁻¹ (p(H*(Φ₁)) - p(H*(Φ₂))))^n`,
the inverse `v⁻¹` is given explicitly by the finite geometric series
`∑_{i < n} (u⁻¹ (p(H*(Φ₁)) - p(H*(Φ₂))))^i ∘ u⁻¹`. -/
theorem evalBarEndRight_inv_eq_geom_sum {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (p : MvPolynomial ι k)
    (u v : (Module.End k (DGCat.barTensor M L).H)ˣ)
    (hu : (u : Module.End k (DGCat.barTensor M L).H) = evalBarEndLeft hcomm p)
    (hv : (v : Module.End k (DGCat.barTensor M L).H) = evalBarEndRight hcomm p)
    (n : ℕ) (ξ : (DGCat.barTensor M L).H)
    (hn : ((((↑u⁻¹ : Module.End k (DGCat.barTensor M L).H) *
      (evalBarEndLeft hcomm p - evalBarEndRight hcomm p)) ^ n) ξ) = 0) :
    (↑v⁻¹ : Module.End k (DGCat.barTensor M L).H) ξ =
      (∑ i ∈ Finset.range n,
        ((↑u⁻¹ : Module.End k (DGCat.barTensor M L).H) *
          (evalBarEndLeft hcomm p - evalBarEndRight hcomm p)) ^ i)
        ((↑u⁻¹ : Module.End k (DGCat.barTensor M L).H) ξ) := by
  let N : Module.End k (DGCat.barTensor M L).H :=
    evalBarEndLeft hcomm p - evalBarEndRight hcomm p
  let Q : Module.End k (DGCat.barTensor M L).H := (↑u⁻¹ : Module.End k _) * N
  have hcN : Commute (u : Module.End k _) N := by
    rw [hu]
    exact (Commute.refl _).sub_right (commute_evalBarEnd hcomm p p)
  have hcuQ : Commute (u : Module.End k _) Q := by
    change (u : Module.End k _) * ((↑u⁻¹ : Module.End k _) * N) =
      ((↑u⁻¹ : Module.End k _) * N) * (u : Module.End k _)
    rw [← mul_assoc, Units.mul_inv, one_mul, mul_assoc, ← hcN.eq, ← mul_assoc, Units.inv_mul,
      one_mul]
  have hv_eq : (v : Module.End k _) = (u : Module.End k _) * (1 - Q) := by
    dsimp only [Q, N]
    rw [hv, mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu, sub_sub_cancel]
  have hmul : (v : Module.End k _) *
      ((∑ i ∈ Finset.range n, Q ^ i) * (↑u⁻¹ : Module.End k (DGCat.barTensor M L).H)) =
      1 - Q ^ n := by
    rw [hv_eq, mul_assoc, ← mul_assoc (1 - Q), mul_neg_geom_sum Q n, sub_mul, one_mul,
      mul_sub, Units.mul_inv, ← mul_assoc, (hcuQ.pow_right n).eq, mul_assoc,
      Units.mul_inv, mul_one]
  have hQ : (Q ^ n) ξ = 0 := hn
  have happly : (v : Module.End k _)
      (((∑ i ∈ Finset.range n, Q ^ i) *
        (↑u⁻¹ : Module.End k (DGCat.barTensor M L).H)) ξ) = ξ := by
    have h1 := congrArg (fun f : Module.End k (DGCat.barTensor M L).H => f ξ) hmul
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hQ, sub_zero] using h1
  have hinv := congrArg (↑v⁻¹ : Module.End k (DGCat.barTensor M L).H) happly
  simpa only [← mul_apply_eq_comp, ← mul_assoc, Units.inv_mul, one_mul] using hinv.symm

/-- **Localization preservation on bar cohomology** (`F l.3161–3176`): for any multiplicative set
`S` of multivariate pin denominators, a map `H*(Bar) → N` is a localization at `S(H*(Φ₁))` if
and only if it is a localization at `S(H*(Φ₂))`, via `isLocalizedModule_right_of_left`. -/
theorem isLocalizedModule_evalBarEnd_iff {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (hgr : ∀ i n, (Φ₁ i).associatedGradedMapH n = (Φ₂ i).associatedGradedMapH n)
    (S : Submonoid (MvPolynomial ι k))
    {N : Type*} [AddCommGroup N] [Module (InsertionAlg Φ₁ Φ₂ hcomm) N]
    (f : (DGCat.barTensor M L).H →ₗ[InsertionAlg Φ₁ Φ₂ hcomm] N) :
    IsLocalizedModule (S.map (evalInsertionLeft hcomm).toMonoidHom) f ↔
      IsLocalizedModule (S.map (evalInsertionRight hcomm).toMonoidHom) f := by
  constructor
  · intro _
    exact isLocalizedModule_right_of_left S (evalInsertionLeft hcomm).toMonoidHom
      (evalInsertionRight hcomm).toMonoidHom f fun d _ x => by
        obtain ⟨n, hn⟩ := evalBarEnd_sub_locallyNilpotent hcomm hgr d x
        exact ⟨n, (InsertionAlg.pow_smul_eq _ n x).trans hn⟩
  · intro _
    exact isLocalizedModule_right_of_left S (evalInsertionRight hcomm).toMonoidHom
      (evalInsertionLeft hcomm).toMonoidHom f fun d _ x => by
        obtain ⟨n, hn⟩ := evalBarEnd_sub_locallyNilpotent hcomm hgr d x
        refine ⟨n, (InsertionAlg.pow_smul_eq _ n x).trans ?_⟩
        have hneg : evalBarEndRight hcomm d - evalBarEndLeft hcomm d =
            -(evalBarEndLeft hcomm d - evalBarEndRight hcomm d) := by abel
        change ((evalBarEndRight hcomm d - evalBarEndLeft hcomm d) ^ n) x = 0
        rw [hneg, neg_pow, mul_apply_eq_comp, hn, map_zero]

/-- **Canonical agreement of localized bar cohomology modules** (`F l.3161–3176`):
for any multiplicative set `S` of multivariate pin denominators, the localized modules
`H*(Bar)[S(H*(Φ₁))⁻¹]` and `H*(Bar)[S(H*(Φ₂))⁻¹]` are canonically isomorphic as modules over the
insertion algebra. -/
def localizedBarCohomologyEquiv {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (hgr : ∀ i n, (Φ₁ i).associatedGradedMapH n = (Φ₂ i).associatedGradedMapH n)
    (S : Submonoid (MvPolynomial ι k)) :
    LocalizedModule (S.map (evalInsertionLeft hcomm).toMonoidHom) (DGCat.barTensor M L).H ≃ₗ[
      InsertionAlg Φ₁ Φ₂ hcomm]
    LocalizedModule (S.map (evalInsertionRight hcomm).toMonoidHom) (DGCat.barTensor M L).H := by
  let S₁ := S.map (evalInsertionLeft hcomm).toMonoidHom
  let S₂ := S.map (evalInsertionRight hcomm).toMonoidHom
  haveI : IsLocalizedModule S₂ (LocalizedModule.mkLinearMap S₁ (DGCat.barTensor M L).H) :=
    (isLocalizedModule_evalBarEnd_iff hcomm hgr S
      (LocalizedModule.mkLinearMap S₁ (DGCat.barTensor M L).H)).mp inferInstance
  exact (IsLocalizedModule.iso S₂ (LocalizedModule.mkLinearMap S₁ (DGCat.barTensor M L).H)).symm

/-- The canonical isomorphism `H*(Bar)[S(H*(Φ₁))⁻¹] ≃ H*(Bar)[S(H*(Φ₂))⁻¹]` commutes with the
localization maps from `H*(Bar)` (F l.3161–3176). -/
theorem localizedBarCohomologyEquiv_mkLinearMap {ι : Type*} {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (hgr : ∀ i n, (Φ₁ i).associatedGradedMapH n = (Φ₂ i).associatedGradedMapH n)
    (S : Submonoid (MvPolynomial ι k)) (ξ : (DGCat.barTensor M L).H) :
    localizedBarCohomologyEquiv hcomm hgr S
        (LocalizedModule.mkLinearMap (S.map (evalInsertionLeft hcomm).toMonoidHom) _ ξ) =
      LocalizedModule.mkLinearMap (S.map (evalInsertionRight hcomm).toMonoidHom) _ ξ := by
  let S₁ := S.map (evalInsertionLeft hcomm).toMonoidHom
  let S₂ := S.map (evalInsertionRight hcomm).toMonoidHom
  have : IsLocalizedModule S₂ (LocalizedModule.mkLinearMap S₁ (DGCat.barTensor M L).H) :=
    (isLocalizedModule_evalBarEnd_iff hcomm hgr S
      (LocalizedModule.mkLinearMap S₁ (DGCat.barTensor M L).H)).mp inferInstance
  exact IsLocalizedModule.iso_symm_apply S₂
    (LocalizedModule.mkLinearMap S₁ (DGCat.barTensor M L).H) ξ

end PolynomialAndLocalization

end ExoticS4.SweepAlgebra
