module

public import ExoticS4.Lib.Homological.DGCat.BarSupport

/-!
# The first two pages of the bar-length filtration

The internal layer cohomology is the first page. The signed bar faces induce
its differential and its homology is the second page (F l.3017–3021).
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A linear map commuting with the differential preserves cocycles. -/
theorem map_closed_of_comm (f : A.V →ₗ[k] B.V) (hf : ∀ x, f (A.d x) = B.d (f x))
    {x : A.V} (hx : A.d x = 0) : B.d (f x) = 0 :=
  (hf x).symm.trans ((congrArg f hx).trans (map_zero _))

/-- A differential-commuting linear map acts on total cohomology. The map may
change the bidegree, as positive-order sweep symbols do (F l.2472–2484). -/
def mapTotalH (f : A.V →ₗ[k] B.V) (hf : ∀ x, f (A.d x) = B.d (f x)) :
    A.H →ₗ[k] B.H :=
  Submodule.mapQ _ _
    (f.restrict (p := A.cocycles) (q := B.cocycles) (fun _ hx => map_closed_of_comm f hf hx))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨f y, (hf y).symm.trans (congrArg f hy)⟩)

@[simp] theorem mapTotalH_cls (f : A.V →ₗ[k] B.V) (hf : ∀ x, f (A.d x) = B.d (f x))
    (x : A.V) (hx : A.d x = 0) :
    mapTotalH f hf (A.cls x hx) = B.cls (f x) (map_closed_of_comm f hf hx) :=
  rfl

end ExoticS4.GComplex

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k}
variable (M : C.RightModule) (L : C.LeftModule)

/-- The signed bar faces take internal cycles to internal cycles (F l.3017–3019). -/
theorem barOuter_closed (n : ℕ) {x : (barLayer M L (n + 1)).V}
    (hx : (barLayer M L (n + 1)).d x = 0) :
    (barLayer M L n).d (barOuter M L n x) = 0 := by
  simp only [barOuter_anti, hx, map_zero, neg_zero]

/-- The first differential acts on internal-layer classes via the actual signed
faces. It decreases length by one and increases total cohomological degree by
one (F l.3017–3019). -/
noncomputable def barPageOneD (n : ℕ) :
    (barLayer M L (n + 1)).H →ₗ[k] (barLayer M L n).H :=
  Submodule.mapQ _ _
    ((barOuter M L n).restrict (p := (barLayer M L (n + 1)).cocycles)
      (q := (barLayer M L n).cocycles) (fun _ hx => barOuter_closed M L n hx))
    (by
      rintro ⟨x, hx⟩ ⟨u, hu⟩
      exact ⟨-barOuter M L n u, by
        simp only [map_neg, barOuter_anti, neg_neg]
        exact congrArg (barOuter M L n) hu⟩)

@[simp] theorem barPageOneD_cls (n : ℕ) (x : (barLayer M L (n + 1)).V)
    (hx : (barLayer M L (n + 1)).d x = 0) :
    barPageOneD M L n ((barLayer M L (n + 1)).cls x hx) =
      (barLayer M L n).cls (barOuter M L n x) (barOuter_closed M L n hx) :=
  rfl

/-- The first differential has bidegree `(1, 0)` in the shifted layers
(F l.3017–3019). -/
theorem barPageOneD_mem_Hdeg (n : ℕ) {h q : ℤ} {ξ : (barLayer M L (n + 1)).H}
    (hξ : ξ ∈ (barLayer M L (n + 1)).Hdeg h q) :
    barPageOneD M L n ξ ∈ (barLayer M L n).Hdeg (h + 1) q := by
  obtain ⟨x, hx, hd, rfl⟩ := (barLayer M L (n + 1)).exists_cls_of_mem_Hdeg hξ
  rw [barPageOneD_cls]
  exact (barLayer M L n).cls_mem_Hdeg _ (barOuter_deg M L n h q x hd)

/-- Two successive first-page differentials vanish (F l.3017–3019). -/
theorem barPageOneD_sq (n : ℕ) (ξ : (barLayer M L (n + 2)).H) :
    barPageOneD M L n (barPageOneD M L (n + 1) ξ) = 0 := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  simp only [barPageOneD_cls, GComplex.cls_eq_zero_iff_exists]
  exact ⟨0, (map_zero _).trans (barOuter_sq M L n x).symm⟩

/-- The first-page cycles at a fixed bar length. At length zero there is no
outgoing bar differential. -/
noncomputable def barPageOneCycles : (n : ℕ) → Submodule k (barLayer M L n).H
  | 0 => ⊤
  | n + 1 => LinearMap.ker (barPageOneD M L n)

/-- The second page at a fixed bar length, summing the internal bidegrees
(F l.3019–3021, 3039–3041). -/
noncomputable abbrev barPageTwo (n : ℕ) : Type :=
  barPageOneCycles M L n ⧸
    (LinearMap.range (barPageOneD M L n)).comap (barPageOneCycles M L n).subtype

/-- The second-page class of a first-page cycle (F l.3043–3046). -/
noncomputable def barPageTwoClass (n : ℕ) :
    barPageOneCycles M L n →ₗ[k] barPageTwo M L n :=
  Submodule.mkQ _

/-- A first-page cycle dies on the second page exactly when it is a face boundary. -/
theorem barPageTwoClass_eq_zero_iff (n : ℕ) (ξ : barPageOneCycles M L n) :
    barPageTwoClass M L n ξ = 0 ↔ ∃ η, barPageOneD M L n η = ξ.val :=
  Submodule.Quotient.mk_eq_zero _

/-- One component below the top, the total differential is the sum of the
internal differential and the face of the top component (F l.3017–3019). -/
theorem barLayerProj_d_succ (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L (n + 1)) :
    barLayerProj M L n ((barTensor M L).d x) =
      (barLayer M L n).d (barLayerProj M L n x) +
        barOuter M L n (barLayerProj M L (n + 1) x) := by
  refine barLength_le M L (n + 1) (LinearMap.eqLocus
    (barLayerProj M L n ∘ₗ (barTensor M L).d)
    ((barLayer M L n).d ∘ₗ barLayerProj M L n +
      barOuter M L n ∘ₗ barLayerProj M L (n + 1))) (fun s hs y => ?_) hx
  simp only [LinearMap.mem_eqLocus, LinearMap.add_apply, LinearMap.comp_apply]
  rcases hs.lt_or_eq with hlt | rfl
  · simp only [barLayerProj_incl_ne M L (Nat.ne_of_lt hlt), map_zero, add_zero]
    exact barLayerProj_d M L n (barLayerIncl_mem_length M L (Nat.le_of_lt_succ hlt) y)
  · simp only [barTensor_d_layerIncl_succ, map_add, barLayerProj_incl,
      barLayerProj_incl_ne M L (Nat.succ_ne_self n), map_zero, zero_add]

/-- The top component of a total cycle gives a cycle on the first length page
(F l.3043–3044). -/
noncomputable def barPageOneTop (n : ℕ) (x : (barTensor M L).V)
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0) :
    barPageOneCycles M L n :=
  ⟨(barLayer M L n).cls _ (barLayerProj_closed M L n hx hz), by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      change barPageOneD M L n _ = 0
      rw [barPageOneD_cls, GComplex.cls_eq_zero_iff_exists]
      refine ⟨-barLayerProj M L n x, ?_⟩
      simpa only [map_neg] using (eq_neg_of_add_eq_zero_right
        ((barLayerProj_d_succ M L n hx).symm.trans
          ((congrArg (barLayerProj M L n) hz).trans (map_zero _)))).symm⟩

/-- A vanishing second-page class supplies a first-page boundary and an
internal primitive at the two indicated lengths (F l.3044–3047). -/
theorem barPageTwoClass_zero_iff_exists_boundary (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0) :
    barPageTwoClass M L n (barPageOneTop M L n x hx hz) = 0 ↔
      ∃ (v : (barLayer M L (n + 1)).V) (u : (barLayer M L n).V),
        (barLayer M L (n + 1)).d v = 0 ∧
          barLayerProj M L n x = barOuter M L n v + (barLayer M L n).d u := by
  rw [barPageTwoClass_eq_zero_iff]
  constructor
  · rintro ⟨η, hη⟩
    obtain ⟨v, hv, rfl⟩ := GComplex.exists_cls η
    rw [barPageOneD_cls] at hη
    change (barLayer M L n).cls (barOuter M L n v) _ =
      (barLayer M L n).cls (barLayerProj M L n x) _ at hη
    have hb := (Submodule.Quotient.eq _).mp hη.symm
    obtain ⟨u, hu⟩ : ∃ u, (barLayer M L n).d u =
        barLayerProj M L n x - barOuter M L n v := hb
    exact ⟨v, u, hv, by rw [hu]; abel⟩
  · rintro ⟨v, u, hv, hu⟩
    refine ⟨(barLayer M L (n + 1)).cls v hv, ?_⟩
    rw [barPageOneD_cls]
    exact (GComplex.cls_eq_of_sub_eq_d _ (barLayerProj_closed M L n hx hz)
      (barOuter_closed M L n hv) u (by rw [hu]; abel)).symm

/-- If a total cycle's top component dies on the second page, its class is
represented at a strictly smaller length (F l.3043–3048). -/
theorem barLengthH_lower_of_pageTwo_zero (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0)
    (hzero : barPageTwoClass M L n (barPageOneTop M L n x hx hz) = 0) :
    (barTensor M L).cls x hz ∈ barLengthBelowH M L n := by
  obtain ⟨v, u, hv, hu⟩ := (barPageTwoClass_zero_iff_exists_boundary M L n hx hz).mp hzero
  exact barLengthH_lower_of_bar_boundary M L n hx hz v hv u hu

section FilteredAction

variable (f : (barTensor M L).V →ₗ[k] (barTensor M L).V)
  (hLength : PreservesLengthLinear M L f)
  (hComm : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x))

/-- The leading action on internal cohomology disregards the lower-length
components of the chain map (F l.3019–3021). -/
noncomputable def barPageOneMap (n : ℕ) : (barLayer M L n).H →ₗ[k] (barLayer M L n).H :=
  GComplex.mapTotalH (barTopLinear M L f n) (barTopLinear_d M L f hLength hComm n)

/-- A length-preserving map commuting with the total differential commutes
with the face differential on internal cohomology. Its off-diagonal
component contributes an internal boundary (F l.3019–3021). -/
theorem barPageOneD_map (n : ℕ) (ξ : (barLayer M L (n + 1)).H) :
    barPageOneD M L n (barPageOneMap M L f hLength hComm (n + 1) ξ) =
      barPageOneMap M L f hLength hComm n (barPageOneD M L n ξ) := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  simp only [barPageOneMap, GComplex.mapTotalH_cls, barPageOneD_cls]
  let y := barLayerIncl M L (n + 1) x
  have hy := hLength (n + 1) y (barLayerIncl_mem_length M L le_rfl x)
  have h := (barLayerProj_d_succ M L n hy).symm.trans
    (congrArg (barLayerProj M L n) (hComm y).symm)
  simp only [y, barTensor_d_layerIncl_succ, hx, map_zero, zero_add] at h
  refine GComplex.cls_eq_of_sub_eq_d _ _ _ (-barLayerProj M L n (f y)) ?_
  change (barLayer M L n).d (-barLayerProj M L n (f y)) =
    barOuter M L n (barLayerProj M L (n + 1) (f y)) -
      barLayerProj M L n (f (barLayerIncl M L n (barOuter M L n x)))
  rw [map_neg, ← h]
  abel

/-- The leading action restricts to first-page cycles (F l.3019–3021). -/
noncomputable def barPageOneCycleMap (n : ℕ) :
    barPageOneCycles M L n →ₗ[k] barPageOneCycles M L n :=
  (barPageOneMap M L f hLength hComm n).restrict (fun ξ hξ => by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      change barPageOneD M L n ξ = 0 at hξ
      change barPageOneD M L n (barPageOneMap M L f hLength hComm (n + 1) ξ) = 0
      rw [barPageOneD_map, hξ, map_zero])

/-- The induced map on the second length page uses only the leading action
on internal cohomology (F l.3019–3021). -/
noncomputable def barPageTwoMap (n : ℕ) : barPageTwo M L n →ₗ[k] barPageTwo M L n :=
  Submodule.mapQ _ _ (barPageOneCycleMap M L f hLength hComm n) (by
    rintro ξ ⟨η, hη⟩
    refine ⟨barPageOneMap M L f hLength hComm (n + 1) η, ?_⟩
    rw [barPageOneD_map, hη]
    rfl)

/-- The second-page leading class of a filtered image is the image of the
original leading class (F l.3020–3021, 3043–3045). -/
theorem barPageTwoMap_top (n : ℕ) (x : (barTensor M L).V) (hx : x ∈ barLength M L n)
    (hz : (barTensor M L).d x = 0) :
    barPageTwoMap M L f hLength hComm n
        (barPageTwoClass M L n (barPageOneTop M L n x hx hz)) =
      barPageTwoClass M L n (barPageOneTop M L n (f x)
        (hLength n x hx) (GComplex.map_closed_of_comm f hComm hz)) := by
  change barPageTwoClass M L n
    (barPageOneCycleMap M L f hLength hComm n (barPageOneTop M L n x hx hz)) = _
  congr 1
  apply Subtype.ext
  exact GComplex.cls_congr _ _ _ (barLayerProj_mapLinear M L f hLength n hx).symm

end FilteredAction

/-- Vanishing of the second page at an exterior prime implies vanishing of
total bar cohomology there (F l.3039–3048). The symbols act on cohomology, and
the chosen length-preserving lifts are required to induce the given actions.
No multiplicative identities are imposed on the lifts on chains. -/
theorem bar_notMem_support_of_barPageTwo
    {S : Type*} [CommRing S] [Module S (barTensor M L).H]
    [∀ n, Module S (barPageTwo M L n)] (p : PrimeSpectrum S)
    (lift : S → (barTensor M L).V →ₗ[k] (barTensor M L).V)
    (hLength : ∀ s, PreservesLengthLinear M L (lift s))
    (hComm : ∀ s x, lift s ((barTensor M L).d x) = (barTensor M L).d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hPage : ∀ s n ξ, barPageTwoMap M L (lift s) (hLength s) (hComm s) n ξ = s • ξ)
    (hSupport : ∀ n, p ∉ Module.support S (barPageTwo M L n)) :
    p ∉ Module.support S (barTensor M L).H := by
  apply bar_notMem_support_of_second_page M L p
  rintro n _ ⟨⟨x, hz⟩, hx, rfl⟩
  obtain ⟨s, hs, hkill⟩ := (Module.notMem_support_iff'.mp (hSupport n))
    (barPageTwoClass M L n (barPageOneTop M L n x hx hz))
  have hx' := hLength s n x hx
  have hz' := GComplex.map_closed_of_comm (lift s) (hComm s) hz
  exact ⟨s, hs, lift s x, hz', (GComplex.mapTotalH_cls (lift s) (hComm s) x hz).symm.trans
      (hTotal s _), hx',
    (barPageTwoClass_zero_iff_exists_boundary M L n hx' hz').mp
      ((barPageTwoMap_top M L (lift s) (hLength s) (hComm s) n x hx hz).symm.trans
        ((hPage s n _).trans hkill))⟩

end ExoticS4.DGCat
