module

public import ExoticS4.Lib.Homological.DGCat.BarMap
public import ExoticS4.Lib.Homological.Cohomology
public import ExoticS4.Lib.Gluing.SweepAlgebra.Width

/-!
# The direct-sum bar-length filtration

F l.2729–2756, 2779–2786: local nilpotence on internal layer cohomology
implies local nilpotence of the difference of end insertions. Chains use
direct sums, so every cycle has finite maximal length. The geometric end
comparison is a separate input.
-/

@[expose] public section

namespace ExoticS4.DGCat

open DirectSum

variable {k : Type} [CommRing k] {C : DGCat k}
variable (M : C.RightModule) (L : C.LeftModule)

/-- Chains of bar length at most `n`, the sum of the ranges of the layer inclusions.
F l.2729–2756. -/
noncomputable def barLength (n : ℕ) : Submodule k (barTensor M L).V :=
  ⨆ s : ℕ, ⨆ (_ : s ≤ n), LinearMap.range (barLayerIncl M L s)

/-- Projection onto an internal bar layer; this is not a chain map on the full bar. -/
noncomputable def barLayerProj (n : ℕ) : (barTensor M L).V →ₗ[k] (barLayer M L n).V :=
  DirectSum.component k ℕ (fun s => (barLayer M L s).V) n

theorem barLength_mono : Monotone (barLength M L) :=
  fun _ _ h => iSup₂_le fun s hs => le_iSup_of_le s (le_iSup_of_le (hs.trans h) le_rfl)

theorem barLayerIncl_mem_length {s n : ℕ} (hs : s ≤ n) (x : (barLayer M L s).V) :
    barLayerIncl M L s x ∈ barLength M L n :=
  Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨x, rfl⟩)

@[simp] theorem barLayerProj_incl (n : ℕ) (x : (barLayer M L n).V) :
    barLayerProj M L n (barLayerIncl M L n x) = x := by
  exact DirectSum.component.lof_self (M := fun s => (barLayer M L s).V) k n x

@[simp] theorem barLayerProj_incl_ne {n s : ℕ} (hne : s ≠ n)
    (x : (barLayer M L s).V) : barLayerProj M L n (barLayerIncl M L s x) = 0 := by
  exact (DirectSum.component.of (M := fun s => (barLayer M L s).V) k n s x).trans
    (dite_eq_right hne)

/-- It suffices to check the individual layers of the finite filtration. -/
theorem barLength_le (n : ℕ) (S : Submodule k (barTensor M L).V)
    (h : ∀ s, s ≤ n → ∀ x, barLayerIncl M L s x ∈ S) : barLength M L n ≤ S :=
  iSup₂_le fun s hs _ ⟨x, hx⟩ => hx ▸ h s hs x

/-- Direct-sum totalization gives every chain a finite maximal length. -/
theorem barLength_exhaustive (x : (barTensor M L).V) : ∃ n, x ∈ barLength M L n :=
  DirectSum.induction_on x ⟨0, zero_mem _⟩
    (fun s y => ⟨s, barLayerIncl_mem_length M L le_rfl y⟩)
    (fun _ _ ⟨n, hn⟩ ⟨m, hm⟩ => ⟨max n m,
      add_mem (barLength_mono M L (le_max_left _ _) hn)
        (barLength_mono M L (le_max_right _ _) hm)⟩)

theorem barLayer_d_mem_length (s : ℕ) (x : (barLayer M L s).V) :
    (barTensor M L).d (barLayerIncl M L s x) ∈ barLength M L s := by
  cases s with
  | zero => simpa only [barTensor_d_layerIncl_zero] using
      barLayerIncl_mem_length M L (n := 0) le_rfl ((barLayer M L 0).d x)
  | succ s => simpa only [barTensor_d_layerIncl_succ] using
      (add_mem (barLayerIncl_mem_length M L (n := s + 1) le_rfl
        ((barLayer M L (s + 1)).d x))
        (barLayerIncl_mem_length M L (Nat.le_succ s) (barOuter M L s x)))

/-- The internal differential and bar faces preserve the finite length filtration. -/
theorem barLength_d (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n) :
    (barTensor M L).d x ∈ barLength M L n :=
  barLength_le M L n ((barLength M L n).comap (barTensor M L).d)
    (fun s hs y => barLength_mono M L hs (barLayer_d_mem_length M L s y)) hx

/-- The filtration induced on cohomology by cycles of length at most `n`.
It is an image of cycles, not the cohomology of the internal layer. -/
noncomputable def barLengthH (n : ℕ) : Submodule k (barTensor M L).H :=
  ((barLength M L n).comap (barTensor M L).cocycles.subtype).map (Submodule.mkQ _)

theorem barLengthH_mono : Monotone (barLengthH M L) :=
  fun _ _ h => Submodule.map_mono (Submodule.comap_mono (barLength_mono M L h))

theorem barLengthH_exhaustive (x : (barTensor M L).H) : ∃ n, x ∈ barLengthH M L n := by
  obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls x
  obtain ⟨n, hn⟩ := barLength_exhaustive M L z
  exact ⟨n, ⟨⟨z, hz⟩, hn, rfl⟩⟩

/-- The strictly lower layers, used when removing the top component at length `n`. -/
noncomputable def barLengthBelow (n : ℕ) : Submodule k (barTensor M L).V :=
  ⨆ s : ℕ, ⨆ (_ : s < n), LinearMap.range (barLayerIncl M L s)

@[simp] theorem barLengthBelow_zero : barLengthBelow M L 0 = ⊥ := by
  simp [barLengthBelow]

@[simp] theorem barLengthBelow_succ (n : ℕ) : barLengthBelow M L (n + 1) = barLength M L n := by
  simp only [barLengthBelow, barLength, Nat.lt_succ_iff]

theorem barLayerIncl_mem_below {s n : ℕ} (hs : s < n) (x : (barLayer M L s).V) :
    barLayerIncl M L s x ∈ barLengthBelow M L n :=
  Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨x, rfl⟩)

theorem barLayerProj_below (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLengthBelow M L n) : barLayerProj M L n x = 0 :=
  (iSup₂_le fun _s hs _ ⟨y, hy⟩ => hy ▸
    barLayerProj_incl_ne M L (Nat.ne_of_lt hs) y :
      barLengthBelow M L n ≤ LinearMap.ker (barLayerProj M L n)) hx

theorem barErase_layer (n s : ℕ) (hs : s ≤ n) (x : (barLayer M L s).V) :
    barLayerIncl M L s x - barLayerIncl M L n
      (barLayerProj M L n (barLayerIncl M L s x)) ∈ barLengthBelow M L n := by
  rcases hs.lt_or_eq with hs | rfl
  · simpa only [barLayerProj_incl_ne M L (Nat.ne_of_lt hs), map_zero, sub_zero] using
      barLayerIncl_mem_below M L hs x
  · simp only [barLayerProj_incl, sub_self, zero_mem]

/-- Subtracting the top summand leaves only strictly lower lengths. -/
theorem barErase_mem (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n) :
    x - barLayerIncl M L n (barLayerProj M L n x) ∈ barLengthBelow M L n := by
  simpa only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply] using
    (barLength_le M L n ((barLengthBelow M L n).comap
      ((LinearMap.id : (barTensor M L).V →ₗ[k] (barTensor M L).V) -
        barLayerIncl M L n ∘ₗ barLayerProj M L n))
      (fun s hs y => by
        simpa only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply] using barErase_layer M L n s hs y) hx)

/-- A vector of length at most `n` whose top component is zero has smaller length. -/
theorem barLength_lower_of_top_zero (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (htop : barLayerProj M L n x = 0) :
    x ∈ barLengthBelow M L n := by
  simpa only [htop, map_zero, sub_zero] using barErase_mem M L n hx

theorem barLayerProj_d_self (n : ℕ) (x : (barLayer M L n).V) :
    barLayerProj M L n ((barTensor M L).d (barLayerIncl M L n x)) =
      (barLayer M L n).d x := by
  cases n with
  | zero => simp only [barTensor_d_layerIncl_zero, barLayerProj_incl]
  | succ n => simp only [barTensor_d_layerIncl_succ, map_add, barLayerProj_incl,
      barLayerProj_incl_ne M L (Nat.ne_of_lt (Nat.lt_succ_self n)), add_zero]

theorem barLength_le_below {s n : ℕ} (h : s < n) :
    barLength M L s ≤ barLengthBelow M L n :=
  barLength_le M L s (barLengthBelow M L n)
    (fun _ ht x => barLayerIncl_mem_below M L (lt_of_le_of_lt ht h) x)

theorem barLayerProj_d_layer (n s : ℕ) (hs : s ≤ n) (x : (barLayer M L s).V) :
    barLayerProj M L n ((barTensor M L).d (barLayerIncl M L s x)) =
      (barLayer M L n).d (barLayerProj M L n (barLayerIncl M L s x)) := by
  rcases hs.lt_or_eq with hs | rfl
  · simpa only [barLayerProj_incl_ne M L (Nat.ne_of_lt hs), map_zero] using
      barLayerProj_below M L n (barLength_le_below M L hs (barLayer_d_mem_length M L s x))
  · simp only [barLayerProj_incl, barLayerProj_d_self]

/-- On a vector of length at most `n`, the top component of `D` is the internal differential. -/
theorem barLayerProj_d (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n) :
    barLayerProj M L n ((barTensor M L).d x) =
      (barLayer M L n).d (barLayerProj M L n x) :=
  barLength_le M L n (LinearMap.eqLocus
    (barLayerProj M L n ∘ₗ (barTensor M L).d)
    ((barLayer M L n).d ∘ₗ barLayerProj M L n))
    (fun s hs y => barLayerProj_d_layer M L n s hs y) hx

theorem barLayerProj_incl_mem (n s : ℕ) {h q : ℤ} {x : (barLayer M L s).V}
    (hx : x ∈ (barLayer M L s).deg h q) :
    barLayerProj M L n (barLayerIncl M L s x) ∈ (barLayer M L n).deg h q := by
  rcases eq_or_ne s n with rfl | hne
  · simpa only [barLayerProj_incl] using hx
  · simp only [barLayerProj_incl_ne M L hne, zero_mem]

/-- Projection to an internal layer preserves both gradings. -/
theorem barLayerProj_mem (n : ℕ) {h q : ℤ} {x : (barTensor M L).V}
    (hx : x ∈ (barTensor M L).deg h q) : barLayerProj M L n x ∈ (barLayer M L n).deg h q :=
  barTensor_deg_le (S := ((barLayer M L n).deg h q).comap (barLayerProj M L n))
    (fun s _y hy => barLayerProj_incl_mem M L n s hy) hx

/-- A linear map preserves bar length if it sends each finite length piece
to itself. This includes positive-arity components that lower length. -/
def PreservesLengthLinear (f : (barTensor M L).V →ₗ[k] (barTensor M L).V) : Prop :=
  ∀ n x, x ∈ barLength M L n → f x ∈ barLength M L n

/-- A chain map preserves bar length when its underlying linear map does. -/
def PreservesLength (f : GComplex.Hom (barTensor M L) (barTensor M L)) : Prop :=
  PreservesLengthLinear M L f.f

theorem PreservesLengthLinear.below {f : (barTensor M L).V →ₗ[k] (barTensor M L).V}
    (hf : PreservesLengthLinear M L f) (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLengthBelow M L n) : f x ∈ barLengthBelow M L n := by
  cases n with
  | zero => simpa only [barLengthBelow_zero, Submodule.mem_bot, map_zero] using
      (congrArg f (show x = 0 from by
        simpa only [barLengthBelow_zero, Submodule.mem_bot] using hx))
  | succ n => simpa only [barLengthBelow_succ] using
      (hf n x (by simpa only [barLengthBelow_succ] using hx))

theorem PreservesLength.below {f : GComplex.Hom (barTensor M L) (barTensor M L)}
    (hf : PreservesLength M L f) (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLengthBelow M L n) : f.f x ∈ barLengthBelow M L n :=
  PreservesLengthLinear.below M L hf n hx

/-- The diagonal component of a length-preserving linear map. -/
noncomputable def barTopLinear (f : (barTensor M L).V →ₗ[k] (barTensor M L).V) (n : ℕ) :
    (barLayer M L n).V →ₗ[k] (barLayer M L n).V :=
  barLayerProj M L n ∘ₗ f ∘ₗ barLayerIncl M L n

/-- The diagonal (length-preserving) component of a filtered map. -/
noncomputable def barTopV (f : GComplex.Hom (barTensor M L) (barTensor M L)) (n : ℕ) :
    (barLayer M L n).V →ₗ[k] (barLayer M L n).V :=
  barTopLinear M L f.f n

theorem barLayerProj_mapLinear (f : (barTensor M L).V →ₗ[k] (barTensor M L).V)
    (hf : PreservesLengthLinear M L f) (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) :
    barLayerProj M L n (f x) = barTopLinear M L f n (barLayerProj M L n x) := by
  exact sub_eq_zero.mp (show barLayerProj M L n (f x) -
    barTopLinear M L f n (barLayerProj M L n x) = 0 from by
      simpa only [map_sub, barTopLinear, LinearMap.comp_apply] using
        barLayerProj_below M L n (hf.below M L n (barErase_mem M L n hx)))

theorem barLayerProj_map (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) :
    barLayerProj M L n (f.f x) = barTopV M L f n (barLayerProj M L n x) :=
  barLayerProj_mapLinear M L f.f hf n hx

theorem barTopLinear_d (f : (barTensor M L).V →ₗ[k] (barTensor M L).V)
    (hf : PreservesLengthLinear M L f)
    (hcomm : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x))
    (n : ℕ) (x : (barLayer M L n).V) :
    barTopLinear M L f n ((barLayer M L n).d x) =
      (barLayer M L n).d (barTopLinear M L f n x) := by
  simpa only [barLayerProj_d_self, barTopLinear, LinearMap.comp_apply] using
    (barLayerProj_mapLinear M L f hf n
      (barLayer_d_mem_length M L n x)).symm.trans
      ((congrArg (barLayerProj M L n) (hcomm (barLayerIncl M L n x))).trans
        (barLayerProj_d M L n (hf n _ (barLayerIncl_mem_length M L le_rfl x))))

theorem barTopV_d (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (n : ℕ) (x : (barLayer M L n).V) :
    barTopV M L f n ((barLayer M L n).d x) =
      (barLayer M L n).d (barTopV M L f n x) :=
  barTopLinear_d M L f.f hf f.comm_apply n x

/-- The top component is a chain map on the internal layer, even when the full map
has positive-arity, length-lowering corrections (F l.2729–2756). -/
noncomputable def barTopMap (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (n : ℕ) : GComplex.Hom (barLayer M L n) (barLayer M L n) where
  f := barTopV M L f n
  comm := LinearMap.ext (barTopV_d M L f hf n)
  deg_le _ _ _ hx := barLayerProj_mem M L n (f.deg_le _ _ (barLayerIncl_mem M L n hx))

/-- The cohomology filtration used by the sweep algebra, now constructed from the bar. -/
noncomputable def barLengthFiltration : SweepAlgebra.LengthFiltration (R := k) (barTensor M L).H where
  piece := barLengthH M L
  exhaustive := barLengthH_exhaustive M L

/-- The strictly smaller length pieces on cohomology. -/
noncomputable def barLengthBelowH (n : ℕ) : Submodule k (barTensor M L).H :=
  ((barLengthBelow M L n).comap (barTensor M L).cocycles.subtype).map (Submodule.mkQ _)

@[simp] theorem barLengthBelowH_zero : barLengthBelowH M L 0 = ⊥ := by
  simp only [barLengthBelowH, barLengthBelow_zero, Submodule.comap_bot,
    Submodule.ker_subtype, Submodule.map_bot]

@[simp] theorem barLengthBelowH_succ (n : ℕ) :
    barLengthBelowH M L (n + 1) = barLengthH M L n := by
  simp only [barLengthBelowH, barLengthBelow_succ, barLengthH]

theorem barLayerProj_closed (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0) :
    (barLayer M L n).d (barLayerProj M L n x) = 0 :=
  (barLayerProj_d M L n hx).symm.trans ((congrArg (barLayerProj M L n) hz).trans (map_zero _))

theorem barTopMap_cls (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0) :
    (barTopMap M L f hf n).mapH
      ((barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz)) =
    (barLayer M L n).cls (barLayerProj M L n (f.f x))
      (barLayerProj_closed M L n (hf n x hx) (f.map_closed hz)) :=
  GComplex.cls_congr _ _ _ (barLayerProj_map M L f hf n hx).symm

theorem barCorrect_mem (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n)
    (u : (barLayer M L n).V) (hu : (barLayer M L n).d u = barLayerProj M L n x) :
    x - (barTensor M L).d (barLayerIncl M L n u) ∈ barLengthBelow M L n :=
  barLength_lower_of_top_zero M L n (sub_mem hx (barLayer_d_mem_length M L n u))
    (by simp only [map_sub, barLayerProj_d_self, hu, sub_self])

theorem barCorrect_closed {x : (barTensor M L).V} (hx : (barTensor M L).d x = 0)
    (n : ℕ) (u : (barLayer M L n).V) :
    (barTensor M L).d (x - (barTensor M L).d (barLayerIncl M L n u)) = 0 := by
  simp only [map_sub, hx, GComplex.d_d, sub_self]

/-- Remove a primitive from the top layer of a cycle without changing its
total cohomology class (F l.2781–2786). -/
theorem barClass_mem_below_of_top_zero (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0)
    (h : (barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz) = 0) :
    (barTensor M L).cls x hz ∈ barLengthBelowH M L n := by
  obtain ⟨u, hu⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp h
  exact ⟨⟨x - (barTensor M L).d (barLayerIncl M L n u), barCorrect_closed M L hz n u⟩,
    barCorrect_mem M L n hx u hu,
    (GComplex.cls_eq_of_sub_eq_d _ hz (barCorrect_closed M L hz n u)
      (barLayerIncl M L n u) (by abel)).symm⟩

/-- The primitive-removal step: a filtered chain map vanishing on internal layer
cohomology lowers the induced filtration on total cohomology. F l.2729–2756. -/
theorem barLengthH_lower (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (n : ℕ) (htop : (barTopMap M L f hf n).mapH = 0)
    {ξ : (barTensor M L).H} (hξ : ξ ∈ barLengthH M L n) :
    f.mapH ξ ∈ barLengthBelowH M L n := by
  obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
  have htopx := barLayerProj_closed M L n hx hz
  have he : (barLayer M L n).cls (barLayerProj M L n (f.f x))
      (barLayerProj_closed M L n (hf n x hx) (f.map_closed hz)) = 0 :=
    (barTopMap_cls M L f hf n hx hz).symm.trans
      ((LinearMap.congr_fun htop ((barLayer M L n).cls _ htopx)).trans rfl)
  exact barClass_mem_below_of_top_zero M L n (hf n x hx) (f.map_closed hz) he

/-- The difference of two chain endomorphisms. -/
noncomputable def barEndSub
    (left right : GComplex.Hom (barTensor M L) (barTensor M L)) :
    GComplex.Hom (barTensor M L) (barTensor M L) where
  f := left.f - right.f
  comm := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
      left.comm_apply, right.comm_apply]
  deg_le h q x hx := by
    simpa only [Submodule.mem_comap, LinearMap.sub_apply] using
      ((barTensor M L).deg h q).sub_mem
        (show left.f x ∈ (barTensor M L).deg h q from left.deg_le h q hx)
        (show right.f x ∈ (barTensor M L).deg h q from right.deg_le h q hx)

theorem barEndSub_preserves
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right) :
    PreservesLength M L (barEndSub M L left right) :=
  fun n x hx => by
    simpa only [barEndSub, LinearMap.sub_apply] using sub_mem (hl n x hx) (hr n x hx)

theorem barEndSub_mapH (left right : GComplex.Hom (barTensor M L) (barTensor M L)) :
    (barEndSub M L left right).mapH = left.mapH - right.mapH := by
  refine LinearMap.ext fun ξ => Quotient.inductionOn ξ (fun z => ?_)
  exact (Submodule.mkQ ((barTensor M L).coboundaries.comap (barTensor M L).cocycles.subtype)).map_sub
    ⟨left.f z, left.map_closed z.property⟩ ⟨right.f z, right.map_closed z.property⟩

theorem barTopV_endSub
    (left right : GComplex.Hom (barTensor M L) (barTensor M L)) (n : ℕ) (x : (barLayer M L n).V) :
    barTopV M L (barEndSub M L left right) n x =
      barTopV M L left n x - barTopV M L right n x := by
  simp only [barTopV, barTopLinear, barEndSub, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]

private theorem cls_sub (A : GComplex k) (x y : A.V) (hx : A.d x = 0) (hy : A.d y = 0) :
    A.cls (x - y) (by simp only [map_sub, hx, hy, sub_self]) = A.cls x hx - A.cls y hy :=
  (Submodule.mkQ (A.coboundaries.comap A.cocycles.subtype)).map_sub ⟨x, hx⟩ ⟨y, hy⟩

theorem barTopMap_endSub_mapH
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right) (n : ℕ) :
    (barTopMap M L (barEndSub M L left right) (barEndSub_preserves M L left right hl hr) n).mapH =
      (barTopMap M L left hl n).mapH - (barTopMap M L right hr n).mapH := by
  refine LinearMap.ext fun ξ => Quotient.inductionOn ξ (fun z => ?_)
  exact (GComplex.cls_congr _ _ _ (barTopV_endSub M L left right n z)).trans
    (cls_sub (barLayer M L n) _ _
      ((barTopMap M L left hl n).map_closed z.property)
      ((barTopMap M L right hr n).map_closed z.property))

theorem barTopMap_endSub_zero
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right) (n : ℕ)
    (htop : (barTopMap M L left hl n).mapH = (barTopMap M L right hr n).mapH) :
    (barTopMap M L (barEndSub M L left right) (barEndSub_preserves M L left right hl hr) n).mapH =
      0 := by
  rw [barTopMap_endSub_mapH M L left right hl hr n, htop, sub_self]

/-- Sharp bound for a filtered endomorphism with zero action on internal layer cohomology. -/
theorem barEnd_pow_kills (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (htop : ∀ n, (barTopMap M L f hf n).mapH = 0)
    (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
    (f.mapH ^ (n + 1)) ξ = 0 :=
  (barLengthFiltration M L).pow_kills f.mapH
    (fun x hx => by simpa only [barLengthBelowH_zero, Submodule.mem_bot, barLengthFiltration] using
      barLengthH_lower M L f hf 0 (htop 0) hx)
    (fun n x hx => by simpa only [barLengthBelowH_succ, barLengthFiltration] using
      barLengthH_lower M L f hf (n + 1) (htop (n + 1)) hx) n ξ hξ

/-- F l.2729–2756: equal end maps on internal layer cohomology have a difference
whose `(n+1)`st power kills every class represented in length at most `n`. -/
theorem end_difference_pow_kills
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right)
    (htop : ∀ n, (barTopMap M L left hl n).mapH = (barTopMap M L right hr n).mapH)
    (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
    ((left.mapH - right.mapH) ^ (n + 1)) ξ = 0 := by
  simpa only [barEndSub_mapH] using barEnd_pow_kills M L (barEndSub M L left right)
    (barEndSub_preserves M L left right hl hr)
    (fun n => barTopMap_endSub_zero M L left right hl hr n (htop n)) n ξ hξ

/-- The constructed bar filtration applies directly to the sweep-algebra local-nilpotence theorem. -/
theorem barEnd_locallyNilpotent (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (htop : ∀ n, (barTopMap M L f hf n).mapH = 0) :
    ∀ ξ : (barTensor M L).H, ∃ N : ℕ, (f.mapH ^ N) ξ = 0 :=
  (barLengthFiltration M L).locallyNilpotent f.mapH
    (fun x hx => by simpa only [barLengthBelowH_zero, Submodule.mem_bot, barLengthFiltration] using
      barLengthH_lower M L f hf 0 (htop 0) hx)
    (fun n x hx => by simpa only [barLengthBelowH_succ, barLengthFiltration] using
      barLengthH_lower M L f hf (n + 1) (htop (n + 1)) hx)

/-- End differences are locally nilpotent, with no bound uniform in all chains.
The finite bound above is the one supplied to `LengthFiltration.pow_kills`. -/
theorem end_difference_locallyNilpotent
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right)
    (htop : ∀ n, (barTopMap M L left hl n).mapH = (barTopMap M L right hr n).mapH) :
    ∀ ξ : (barTensor M L).H, ∃ N : ℕ, ((left.mapH - right.mapH) ^ N) ξ = 0 := by
  simpa only [barEndSub_mapH] using
    barEnd_locallyNilpotent M L (barEndSub M L left right)
      (barEndSub_preserves M L left right hl hr)
      (fun n => barTopMap_endSub_zero M L left right hl hr n (htop n))

private theorem bar_iterated_class (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (n j : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0) :
    ∃ (y : (barTensor M L).V) (hy : y ∈ barLength M L n) (hw : (barTensor M L).d y = 0),
      (f.mapH ^ j) ((barTensor M L).cls x hz) = (barTensor M L).cls y hw ∧
      ((barTopMap M L f hf n).mapH ^ j)
          ((barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz)) =
        (barLayer M L n).cls (barLayerProj M L n y) (barLayerProj_closed M L n hy hw) := by
  induction j with
  | zero => exact ⟨x, hx, hz, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy, hw, ht, hl⟩ := ih
    exact ⟨f.f y, hf n y hy, f.map_closed hw,
      by rw [pow_succ', mul_apply_eq_comp, ht, GComplex.Hom.mapH_cls],
      by rw [pow_succ', mul_apply_eq_comp, hl, barTopMap_cls M L f hf n hy hw]⟩

/-- If a length-preserving endomorphism is locally nilpotent on each internal
layer of the sewn bar, it is locally nilpotent on total cohomology. The power
needed to drop a length is allowed to depend on the cycle (F l.2779–2786). -/
theorem barEnd_locallyNilpotent_of_layers
    (f : GComplex.Hom (barTensor M L) (barTensor M L)) (hf : PreservesLength M L f)
    (hlayers : ∀ n (ξ : (barLayer M L n).H), ∃ j,
      ((barTopMap M L f hf n).mapH ^ j) ξ = 0) :
    ∀ ξ : (barTensor M L).H, ∃ j, (f.mapH ^ j) ξ = 0 := by
  have lowers (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
      ∃ j, (f.mapH ^ j) ξ ∈ barLengthBelowH M L n := by
    obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
    obtain ⟨j, hj⟩ := hlayers n
      ((barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz))
    obtain ⟨y, hy, hw, ht, hl⟩ := bar_iterated_class M L f hf n j hx hz
    exact ⟨j, ht.symm ▸ barClass_mem_below_of_top_zero M L n hy hw (hl.symm.trans hj)⟩
  suffices ∀ n (ξ : (barTensor M L).H), ξ ∈ barLengthH M L n → ∃ j, (f.mapH ^ j) ξ = 0 by
    intro ξ
    obtain ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
    exact this n ξ hn
  intro n
  induction n with
  | zero =>
    intro ξ hξ
    obtain ⟨j, hj⟩ := lowers 0 ξ hξ
    exact ⟨j, by simpa only [barLengthBelowH_zero, Submodule.mem_bot] using hj⟩
  | succ n ih =>
    intro ξ hξ
    obtain ⟨j, hj⟩ := lowers (n + 1) ξ hξ
    rw [barLengthBelowH_succ] at hj
    obtain ⟨i, hi⟩ := ih _ hj
    exact ⟨i + j, by simpa only [pow_add, mul_apply_eq_comp] using hi⟩

/-- Closed-page version of the end-action descent, given local nilpotence of
the difference on internal cohomology (F l.2770–2786). -/
theorem end_difference_locallyNilpotent_of_layers
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right)
    (htop : ∀ n (ξ : (barLayer M L n).H), ∃ j,
      (((barTopMap M L left hl n).mapH - (barTopMap M L right hr n).mapH) ^ j) ξ = 0) :
    ∀ ξ : (barTensor M L).H, ∃ j, ((left.mapH - right.mapH) ^ j) ξ = 0 := by
  simpa only [barEndSub_mapH] using
    barEnd_locallyNilpotent_of_layers M L (barEndSub M L left right)
      (barEndSub_preserves M L left right hl hr)
      (fun n => by rw [barTopMap_endSub_mapH M L left right hl hr n]; exact htop n)

end ExoticS4.DGCat
