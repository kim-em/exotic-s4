module

public import ExoticS4.Lib.Gluing.OneInputDiskMovies
public import ExoticS4.Lib.Movie.LeeRoundedRecognition
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend

/-!
# Small-input Khovanov ball evaluations and lasagna laws

This module connects the nullary and one-input disk movies of `OneInputDiskMovies` and
`SmallDiskMovies` (without assuming `IsInUnitBall`) to `KhovanovBallReading` and proves the
`n ≤ 1` cases of the Khovanov lasagna laws (MWW Theorem 5.2, l.1035–1125;
F l.199–210, 582–601, 1287–1302):

1. `KhovanovBallReading` constructors and evaluations for `n = 0` and `n = 1` without assuming
   `IsInUnitBall`.
2. Capping of nullary spherical cobordisms (`capEmpty`), codimension-two complement
   connectedness for framed surfaces in `ℝ⁴`, exact characterization of `presentsBall` for
   `n ≤ 1` via ambient filling isotopy, and equivalence between `capEmpty.Isotopic` and
   `filling.Isotopic` for nullary shells.
3. Unit-ball isotopy compression, inner-fixed lifting to `SphericalCobordism.Isotopic`,
   substitution congruence under ambient isotopy, radial filling isotopy, and canonical
   composition `SphericalCobordism.comp` of collared spherical cobordisms.
4. Independence of the presenting spherical cobordism for `n ≤ 1` and all five
   `KhovanovLasagnaLaws` (empty vacuum, shell evaluation, radial unit, signed isotopy
   invariance for `n ≤ 1`, and signed substitution for `0 → 1` and `1 → 1`) from
   `SphericalFunctoriality`.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Set Metric Filter TauCeti Movie Gl2.Tangle Topology
open scoped Manifold ContDiff Topology TensorProduct BigOperators

/-! ### Section 1: Koszul signs for `n ≤ 1` and symmetry of spherical isotopy -/

namespace Lasagna.SignedInputs

/-- On a subsingleton index set, there are no distinct unordered pairs, so every Koszul
reordering sign is `1` (F l.203–210). -/
theorem signOfPositions_of_subsingleton {B : Type*} [Fintype B] [Subsingleton B]
    (h : B → ℤ) (a b : B → ℕ) : signOfPositions h a b = 1 := by
  unfold signOfPositions
  refine Finset.prod_eq_one fun p _ => ?_
  refine p.ind fun x y => ?_
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  simp [pairSignOfPositions]

end Lasagna.SignedInputs

namespace Filling

variable {k : Type} [CommRing k] {H : FramedLink → Type}
  [∀ ℓ, AddCommGroup (H ℓ)] [∀ ℓ, Module k (H ℓ)]
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Any signed isotopy of fillings with at most one input ball has sign `1` and underlies
an ambient filling isotopy (F l.203–207). -/
theorem SignedIsotopy.sign_eq_one_of_le_one {grade : ∀ ℓ, ℤ → Submodule k (H ℓ)}
    {F F' : Filling H W o c} {ε : ℤˣ} (h : F.SignedIsotopy grade F' ε) (hn : F.n ≤ 1) :
    ε = 1 ∧ F.Isotopic F' := by
  cases h with
  | ordered hiso _ => exact ⟨rfl, _, _, hiso⟩
  | homogeneous hiso degree _ =>
    have : Subsingleton (Fin F.n) := ⟨fun i j => Fin.ext (by omega)⟩
    exact ⟨Lasagna.SignedInputs.signOfPositions_of_subsingleton degree _ _, _, _, hiso⟩

/-- Any signed substitution of a filling with at most one input into a one-input filling
has sign `1` and underlies a geometric substitution (F l.207–210). -/
theorem SignedSubst.sign_eq_one_of_le_one {grade : ∀ ℓ, ℤ → Submodule k (H ℓ)}
    {F : Filling H W o c} {i : Fin F.n} {G : BallFilling H (F.link i)}
    {F' : Filling H W o c} {ε : ℤˣ} (h : F.SignedSubst grade i G F' ε)
    (hnF : F.n = 1) (hnG : G.n ≤ 1) :
    ε = 1 ∧ F.IsSubst i G F' := by
  cases h with
  | ordered hord =>
    obtain ⟨e, _, hs⟩ := hord
    exact ⟨rfl, e, hs⟩
  | homogeneous hs outer inner _ _ =>
    have hE : IsEmpty {j : Fin F.n // j ≠ i} :=
      ⟨fun j => j.property (Fin.ext (by have := j.val.isLt; have := i.isLt; omega))⟩
    have : Subsingleton (Fin G.n) := ⟨fun a b => Fin.ext (by omega)⟩
    have : Subsingleton ({j : Fin F.n // j ≠ i} ⊕ Fin G.n) :=
      ⟨fun x y => by
        rcases x with x | x
        · exact hE.elim x
        · rcases y with y | y
          · exact hE.elim y
          · exact congrArg Sum.inr (Subsingleton.elim x y)⟩
    exact ⟨Lasagna.SignedInputs.signOfPositions_of_subsingleton _ _ _, _, hs⟩

end Filling

namespace Movie.SphericalCobordism

/-- Symmetry of ambient isotopy relative to both spherical end collars (F l.582–601). -/
theorem Isotopic.symm {source target : FramedLink} {S T : SphericalCobordism source target}
    (h : S.Isotopic T) : T.Isotopic S := by
  obtain ⟨Φ, e, ⟨a, b, ha, hb, hcol⟩, ⟨K, hK, hfix⟩, htag, hchart, hcar, hframe⟩ := h
  have hsymm_fix (t : unitInterval) (y : E4) (hy : Φ (t, y) = y) : Φ.symm (t, y) = y :=
    (congrArg (fun z => Φ.symm (t, z)) hy).symm.trans (Φ.symm_apply_mk_apply t y)
  refine ⟨Φ.symm, e.symm, ⟨a, b, ha, hb, fun t y hy => hsymm_fix t y (hcol t y hy)⟩,
    ⟨K, hK, fun t y hy => hsymm_fix t y (hfix t y hy)⟩, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using (htag (e.symm i)).symm
  · refine (hchart (e.symm i)).mono fun y hy => ?_
    simpa only [Equiv.apply_symm_apply, Diffeotopy.final_symm,
      Diffeomorph.symm_apply_apply] using congrArg Φ.final.symm hy.symm
  · rw [Diffeotopy.final_symm, hcar, image_image]
    simp only [Diffeomorph.symm_apply_apply, image_id']
  · rw [Diffeotopy.final_symm, hcar]
    refine (eventually_nhdsSet_image_symm Φ.final.toHomeomorph hframe).mono fun x hx => ?_
    change T.filling.surface.f (Φ.final (Φ.final.symm x)) =
      S.filling.surface.f (Φ.final.symm x) at hx
    simpa only [Diffeomorph.apply_symm_apply] using hx.symm

end Movie.SphericalCobordism

/-! ### Section 2: `n = 0` and `n = 1` Khovanov ball evaluations (without `IsInUnitBall`) -/

namespace KhovanovBallReading

variable {k : Type} [Field k] (T : FunctorialGl2Theory k)

/-- A spherical cobordism from the single input link of a one-input ball filling defines
an exterior evaluation using the canonical one-factor tensor identification
(MWW l.1045–1076; F l.203–207, 1294–1302). -/
def ofOneInputShell {ℓ : FramedLink} {B : BallFilling (fun _ => Unit) ℓ} (hn : B.n = 1)
    (S : SphericalCobordism (B.link ⟨0, by omega⟩) ℓ) : KhovanovBallReading T B :=
  letI : Subsingleton (Fin B.n) := ⟨fun i j => Fin.ext (by omega)⟩
  let i₀ : Fin B.n := ⟨0, by omega⟩
  { incoming := B.link i₀
    shell := S
    split := PiTensorProduct.subsingletonEquiv i₀
    split_mem_grade := by
      intro degree x hx
      rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
      have hsum : ∑ i : Fin B.n, degree i = degree i₀ :=
        Finset.sum_eq_single i₀ (fun j _ hj => (hj (Subsingleton.elim j i₀)).elim)
          (fun h => (h (Finset.mem_univ _)).elim)
      rw [hsum]
      exact hx i₀ }

/-- Evaluating `ofOneInputShell` on a pure tensor applies the spherical cobordism map to
the sole input label (MWW l.1045–1076; F l.1294–1302). -/
theorem ofOneInputShell_evaluate_tprod {ℓ : FramedLink} {B : BallFilling (fun _ => Unit) ℓ}
    (hn : B.n = 1) (S : SphericalCobordism (B.link ⟨0, by omega⟩) ℓ)
    (x : ∀ i : Fin B.n, T.linkHomology (B.link i)) :
    (ofOneInputShell T hn S).evaluate (PiTensorProduct.tprod k x) =
      T.cobordismMap S (x ⟨0, by omega⟩) := by
  let : Subsingleton (Fin B.n) := ⟨fun i j => Fin.ext (by omega)⟩
  change T.cobordismMap S (PiTensorProduct.subsingletonEquiv (⟨0, by omega⟩ : Fin B.n)
    (PiTensorProduct.tprod k x)) = T.cobordismMap S (x ⟨0, by omega⟩)
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- Khovanov ball evaluation data for any nullary ball filling `B` (`hn : B.n = 0`), given a
`FunctorialGl2Theory k` and `normalization`, without assuming `B.IsInUnitBall`
(MWW Theorem 5.2, l.1070–1076; F l.1294–1302). -/
def nullaryReading
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 0) :
    KhovanovBallReading T B :=
  ofNullaryShell T hn (ClosedDiskMovies.nullaryExteriorUnnormalized B hn) normalization

/-- On a pure tensor, `nullaryReading` evaluates the unnormalized nullary exterior on the
empty-foam vacuum class (MWW l.1070–1076; F l.1294–1302). -/
theorem nullaryReading_evaluate_tprod
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 0)
    (x : ∀ i : Fin B.n, T.linkHomology (B.link i)) :
    (nullaryReading T normalization B hn).evaluate (PiTensorProduct.tprod k x) =
      T.cobordismMap (ClosedDiskMovies.nullaryExteriorUnnormalized B hn)
        ((T.emptyLinkEquivVacuum normalization).symm T.vacuumClass) :=
  ofNullaryShell_evaluate_tprod T hn _ normalization x

/-- Khovanov ball evaluation data for any one-input ball filling `B` (`hn : B.n = 1`), given a
`FunctorialGl2Theory k`, without assuming `B.IsInUnitBall`
(MWW Theorem 5.2, l.1045–1076; F l.203–207, 1294–1302). -/
def oneInputReading {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1) :
    KhovanovBallReading T B :=
  ofOneInputShell T hn (ClosedDiskMovies.oneInputExterior B hn)

/-- On a pure tensor, `oneInputReading` evaluates the one-input exterior on the sole
input class (MWW l.1045–1076; F l.1294–1302). -/
theorem oneInputReading_evaluate_tprod {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ)
    (hn : B.n = 1) (x : ∀ i : Fin B.n, T.linkHomology (B.link i)) :
    (oneInputReading T B hn).evaluate (PiTensorProduct.tprod k x) =
      T.cobordismMap (ClosedDiskMovies.oneInputExterior B hn) (x ⟨0, by omega⟩) :=
  ofOneInputShell_evaluate_tprod T hn _ x

/-- Direct Khovanov evaluation of an arbitrary nullary labelled ball filling
(MWW Theorem 5.2, l.1070–1087; F l.1294–1302). -/
def nullaryEval
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) (hn : F.n = 0) :
    T.linkHomology ℓ :=
  (nullaryReading T normalization F.geometry hn).evaluate (PiTensorProduct.tprod k F.label)

/-- Direct Khovanov evaluation of an arbitrary one-input labelled ball filling
(MWW Theorem 5.2, l.1045–1087; F l.1294–1302). -/
def oneInputEval {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) (hn : F.n = 1) :
    T.linkHomology ℓ :=
  (oneInputReading T F.geometry hn).evaluate (PiTensorProduct.tprod k F.label)

theorem nullaryEval_eq
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) (hn : F.n = 0) :
    nullaryEval T normalization F hn =
      T.cobordismMap (ClosedDiskMovies.nullaryExteriorUnnormalized F.geometry hn)
        ((T.emptyLinkEquivVacuum normalization).symm T.vacuumClass) :=
  nullaryReading_evaluate_tprod T normalization F.geometry hn F.label

theorem oneInputEval_eq {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) (hn : F.n = 1) :
    oneInputEval T F hn =
      T.cobordismMap (ClosedDiskMovies.oneInputExterior F.geometry hn)
        (F.label ⟨0, by omega⟩) :=
  oneInputReading_evaluate_tprod T F.geometry hn F.label

theorem oneInputEval_update_add {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ)
    (hn : F.n = 1) (i : Fin F.n) (v w : T.linkHomology (F.link i)) :
    oneInputEval T (F.updateLabel i (v + w)) hn =
      oneInputEval T (F.updateLabel i v) hn + oneInputEval T (F.updateLabel i w) hn :=
  (congrArg (oneInputReading T F.geometry hn).evaluate
    ((PiTensorProduct.tprod k).map_update_add F.label i v w)).trans (map_add _ _ _)

theorem oneInputEval_update_smul {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ)
    (hn : F.n = 1) (i : Fin F.n) (a : k) (v : T.linkHomology (F.link i)) :
    oneInputEval T (F.updateLabel i (a • v)) hn =
      a • oneInputEval T (F.updateLabel i v) hn :=
  (congrArg (oneInputReading T F.geometry hn).evaluate
    ((PiTensorProduct.tprod k).map_update_smul F.label i a v)).trans (map_smul _ _ _)

theorem nullaryEval_mem_grade
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) (hn : F.n = 0)
    (degree : Fin F.n → ℤ) (hx : ∀ i, F.label i ∈ T.linkGrade (F.link i) (degree i)) :
    nullaryEval T normalization F hn ∈ T.linkGrade ℓ (∑ i, degree i) :=
  T.cobordismMap_mem_linkGrade _
    ((nullaryReading T normalization F.geometry hn).split_mem_grade degree F.label hx)

theorem oneInputEval_mem_grade {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ)
    (hn : F.n = 1) (degree : Fin F.n → ℤ)
    (hx : ∀ i, F.label i ∈ T.linkGrade (F.link i) (degree i)) :
    oneInputEval T F hn ∈ T.linkGrade ℓ (∑ i, degree i) :=
  T.cobordismMap_mem_linkGrade _
    ((oneInputReading T F.geometry hn).split_mem_grade degree F.label hx)

end KhovanovBallReading

/-! ### Section 3: Capping nullary cobordisms, codimension-two complement connectedness,
and exact characterization of `presentsBall` for `n ≤ 1` -/

namespace Filling

/-- Two fillings obtained by substituting the same inner filling into the same outer
filling at the same slot are stationarily isotopic (MWW Definition 5.3, l.1762–1765). -/
theorem IsSubst.isotopic_of_same_args {H : FramedLink → Type}
    {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    {F : Filling H W o c} {i : Fin F.n} {G : BallFilling H (F.link i)}
    {H₁ H₂ : Filling H W o c} (h₁ : F.IsSubst i G H₁) (h₂ : F.IsSubst i G H₂) :
    H₁.Isotopic H₂ := by
  obtain ⟨e₁, h₁_out, h₁_in, h₁_car, h₁_fout, h₁_fin⟩ := h₁
  obtain ⟨e₂, h₂_out, h₂_in, h₂_car, h₂_fout, h₂_fin⟩ := h₂
  let e : Fin H₁.n ≃ Fin H₂.n := e₁.trans e₂.symm
  refine ⟨Diffeotopy.refl (𝓡 4) ∞ W, e,
    ⟨∅, isCompact_empty, fun _ _ _ => Diffeotopy.refl_apply _⟩, fun j => ?_, fun j => ?_,
    ?_, ?_⟩
  · rcases h : e₁ j with a | b
    · have hej : e j = e₂.symm (.inl a) := by simp [e, h]
      have hj : j = e₁.symm (.inl a) := by rw [← h, Equiv.symm_apply_apply]
      rw [hej, hj]
      exact (h₂_out a).1.trans (h₁_out a).1.symm
    · have hej : e j = e₂.symm (.inr b) := by simp [e, h]
      have hj : j = e₁.symm (.inr b) := by rw [← h, Equiv.symm_apply_apply]
      rw [hej, hj]
      exact (h₂_in b).1.trans (h₁_in b).1.symm
  · rcases h : e₁ j with a | b
    · have hej : e j = e₂.symm (.inl a) := by simp [e, h]
      have hj : j = e₁.symm (.inl a) := by rw [← h, Equiv.symm_apply_apply]
      rw [hej, hj]
      filter_upwards [(h₁_out a).2, (h₂_out a).2] with y hy₁ hy₂
      simpa only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq] using hy₂.trans hy₁.symm
    · have hej : e j = e₂.symm (.inr b) := by simp [e, h]
      have hj : j = e₁.symm (.inr b) := by rw [← h, Equiv.symm_apply_apply]
      rw [hej, hj]
      filter_upwards [(h₁_in b).2, (h₂_in b).2] with y hy₁ hy₂
      simpa only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq] using hy₂.trans hy₁.symm
  · simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, image_id]
    exact h₂_car.trans h₁_car.symm
  · simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq]
    rw [h₁_car, nhdsSet_union, eventually_sup]
    refine ⟨?_, ?_⟩
    · filter_upwards [h₁_fout, h₂_fout] with x hx₁ hx₂
      exact hx₂.trans hx₁.symm
    · obtain ⟨U, hUo, hBU, hinj, hloc⟩ := F.isBallChart i
      have hlocOn : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (F.chart i) U :=
        fun y => (hloc y y.property).1
      let Φchart := hlocOn.partialDiffeomorphOfInjOn hUo hinj
      have hsub : G.surface.carrier ∩ closedBall (0 : E4) 1 ⊆ U :=
        inter_subset_right.trans hBU
      have hEq : ∀ᶠ y in 𝓝ˢ (G.surface.carrier ∩ closedBall (0 : E4) 1),
          H₂.surface.f (F.chart i y) = H₁.surface.f (F.chart i y) := by
        filter_upwards [h₁_fin, h₂_fin] with y hy₁ hy₂
        exact hy₂.trans hy₁.symm
      obtain ⟨V, hVo, hsubV, hVeq⟩ := eventually_nhdsSet_iff_exists.mp hEq
      have himg_open : IsOpen (F.chart i '' (U ∩ V)) := by
        have hsrc : U ∩ V ⊆ Φchart.toOpenPartialHomeomorph.source := by
          rw [PartialDiffeomorph.toOpenPartialHomeomorph_source,
            IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
          exact inter_subset_left
        have heq_img : F.chart i '' (U ∩ V) = Φchart.toOpenPartialHomeomorph '' (U ∩ V) :=
          image_congr fun y _ =>
            (congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn hlocOn hUo hinj) y).symm
        rw [heq_img]
        exact Φchart.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hUo.inter hVo) hsrc
      refine eventually_of_mem (himg_open.mem_nhdsSet.mpr ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, ⟨hsub hy, hsubV hy⟩, rfl⟩
      · rintro _ ⟨y, ⟨_, hyV⟩, rfl⟩
        exact hVeq y hyV

end Filling

section CodimTwoConnected

/-- Elementary point-set topology criterion: removing a closed subset `Z` whose every
point admits arbitrarily small open neighborhoods with connected nonempty complement leaves
a connected space connected. -/
private theorem isPreconnected_compl_of_local_connected {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {Z : Set X} (hZ : IsClosed Z)
    (hlocal : ∀ z ∈ Z, ∀ O, IsOpen O → z ∈ O →
      ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧ IsPreconnected (W \ Z) ∧ (W \ Z).Nonempty) :
    IsPreconnected Zᶜ := by
  intro A B hA hB hcover hZA hZB
  by_contra hdisj
  have hAB : Disjoint (Zᶜ ∩ A) (Zᶜ ∩ B) :=
    disjoint_left.mpr fun x hxA hxB => hdisj ⟨x, hxA.1, hxA.2, hxB.2⟩
  let A' : Set X := (Zᶜ ∩ A) ∪ {z ∈ Z | ∃ W, IsOpen W ∧ z ∈ W ∧ W \ Z ⊆ A}
  let B' : Set X := (Zᶜ ∩ B) ∪ {z ∈ Z | ∃ W, IsOpen W ∧ z ∈ W ∧ W \ Z ⊆ B}
  have hA'_open : IsOpen A' := by
    rw [isOpen_iff_forall_mem_open]
    rintro x (hx | ⟨_, W, hWo, hxW, hWA⟩)
    · exact ⟨Zᶜ ∩ A, subset_union_left, hZ.isOpen_compl.inter hA, hx⟩
    · refine ⟨W, fun y hyW => ?_, hWo, hxW⟩
      by_cases hyZ : y ∈ Z
      · exact .inr ⟨hyZ, W, hWo, hyW, hWA⟩
      · exact .inl ⟨hyZ, hWA ⟨hyW, hyZ⟩⟩
  have hB'_open : IsOpen B' := by
    rw [isOpen_iff_forall_mem_open]
    rintro x (hx | ⟨_, W, hWo, hxW, hWB⟩)
    · exact ⟨Zᶜ ∩ B, subset_union_left, hZ.isOpen_compl.inter hB, hx⟩
    · refine ⟨W, fun y hyW => ?_, hWo, hxW⟩
      by_cases hyZ : y ∈ Z
      · exact .inr ⟨hyZ, W, hWo, hyW, hWB⟩
      · exact .inl ⟨hyZ, hWB ⟨hyW, hyZ⟩⟩
  have hcover' : (univ : Set X) ⊆ A' ∪ B' := by
    intro x _
    by_cases hxZ : x ∈ Z
    · obtain ⟨W, hWo, hxW, _, hconn, hne⟩ := hlocal x hxZ univ isOpen_univ (mem_univ x)
      have hsub : W \ Z ⊆ (Zᶜ ∩ A) ∪ (Zᶜ ∩ B) := fun y hy =>
        (hcover hy.2).elim (fun h => .inl ⟨hy.2, h⟩) (fun h => .inr ⟨hy.2, h⟩)
      rcases hconn.subset_or_subset (hZ.isOpen_compl.inter hA) (hZ.isOpen_compl.inter hB)
          hAB hsub with h | h
      · exact .inl (.inr ⟨hxZ, W, hWo, hxW, fun y hy => (h hy).2⟩)
      · exact .inr (.inr ⟨hxZ, W, hWo, hxW, fun y hy => (h hy).2⟩)
    · exact (hcover hxZ).elim (fun h => .inl (.inl ⟨hxZ, h⟩)) (fun h => .inr (.inl ⟨hxZ, h⟩))
  have hdisj' : Disjoint A' B' := by
    rw [disjoint_left]
    rintro x (hxA | ⟨hxZ, W₁, hW₁o, hxW₁, hW₁A⟩) (hxB | ⟨_, W₂, hW₂o, hxW₂, hW₂B⟩)
    · exact disjoint_left.mp hAB hxA hxB
    · exact hxA.1 ‹x ∈ Z›
    · exact hxB.1 hxZ
    · obtain ⟨W, _, _, hWsub, _, ⟨w, hwW, hwZ⟩⟩ :=
        hlocal x hxZ (W₁ ∩ W₂) (hW₁o.inter hW₂o) ⟨hxW₁, hxW₂⟩
      have hwA : w ∈ A := hW₁A ⟨(hWsub hwW).1, hwZ⟩
      have hwB : w ∈ B := hW₂B ⟨(hWsub hwW).2, hwZ⟩
      exact disjoint_left.mp hAB ⟨hwZ, hwA⟩ ⟨hwZ, hwB⟩
  obtain ⟨x, -, hxA', hxB'⟩ := isPreconnected_univ A' B' hA'_open hB'_open hcover'
    (let ⟨a, haZ, haA⟩ := hZA; ⟨a, mem_univ a, .inl ⟨haZ, haA⟩⟩)
    (let ⟨b, hbZ, hbB⟩ := hZB; ⟨b, mem_univ b, .inl ⟨hbZ, hbB⟩⟩)
  exact disjoint_left.mp hdisj' hxA' hxB'

/-- A punctured open ball in `ℝ²` is connected and nonempty. -/
private theorem isConnected_ball_sdiff_zero_E2 {ε : ℝ} (hε : 0 < ε) :
    IsConnected (ball (0 : E2) ε \ {0}) := by
  let S := sphere (0 : E2) 1
  have hs : IsConnected S := isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp [E2])) 0 zero_le_one
  have hi : IsConnected (Ioo (0 : ℝ) ε) :=
    ⟨⟨ε / 2, by linarith, by linarith⟩, isPreconnected_Ioo⟩
  let f : S × Ioo (0 : ℝ) ε → E2 := fun p => p.2.val • p.1.val
  have hrange : range f = ball (0 : E2) ε \ {0} := by
    ext v
    constructor
    · rintro ⟨⟨u, r⟩, rfl⟩
      have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hr0 : 0 < r.val := r.property.1
      have hre : r.val < ε := r.property.2
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
        exact hre
      · intro hv0
        have hn := congrArg norm hv0
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one, norm_zero] at hn
        linarith
    · rintro ⟨hv, hv0⟩
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr (by simpa using hv0)
      have hlt : ‖v‖ < ε := mem_ball_zero_iff.mp hv
      refine ⟨⟨⟨‖v‖⁻¹ • v, ?_⟩, ⟨‖v‖, hnv, hlt⟩⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
      · simp [f, smul_smul, mul_inv_cancel₀ hnv.ne']
  rw [← hrange]
  have himg : range f = (fun p : E2 × ℝ => p.2 • p.1) '' (S ×ˢ Ioo (0 : ℝ) ε) := by
    ext v
    constructor
    · rintro ⟨⟨⟨u, hu⟩, ⟨r, hr⟩⟩, rfl⟩
      exact ⟨(u, r), ⟨hu, hr⟩, rfl⟩
    · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨r, hr⟩), rfl⟩
  rw [himg]
  exact (hs.prod hi).image (fun p : E2 × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn

/-- **Codimension-two complement connectedness** (F l.582–601): the complement of a closed
framed surface (without input holes) in `ℝ⁴` is connected. -/
theorem isConnected_compl_of_isFramedSurface_empty {S : SurfaceData E4}
    (hS : IsFramedSurface S ∅) : IsConnected S.carrierᶜ := by
  have hlocal : ∀ z ∈ S.carrier, ∀ O, IsOpen O → z ∈ O →
      ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧
        IsPreconnected (W \ S.carrier) ∧ (W \ S.carrier).Nonempty := by
    intro z hz O hO hzO
    have hsmooth : ContDiffAt ℝ ∞ S.f z := by
      have hm := hS.smooth.self_of_nhdsSet z hz
      exact (contMDiffAt_iff_contDiffAt).mp hm
    have hsubm : Function.Surjective (fderiv ℝ S.f z) := by
      have hm := hS.submersion z hz
      rwa [mfderiv_eq_fderiv] at hm
    have hzeros : ∀ᶠ y in 𝓝 z, S.f y = 0 → y ∈ S.carrier := by
      filter_upwards [eventually_nhdsSet_iff_forall.mp hS.zeros z hz] with y hy h0
      exact (hy h0).resolve_right (notMem_empty y)
    let L : E4 →L[ℝ] E2 := fderiv ℝ S.f z
    let K : Submodule ℝ E4 := LinearMap.ker L.toLinearMap
    have hfinK : Module.finrank ℝ K = 2 := by
      have hr := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
      have hrange : LinearMap.range L.toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr hsubm
      rw [hrange, finrank_top] at hr
      have h4 : Module.finrank ℝ E4 = 4 := by simp [E4]
      have h2 : Module.finrank ℝ E2 = 2 := by simp [E2]
      change Module.finrank ℝ E2 + Module.finrank ℝ K = Module.finrank ℝ E4 at hr
      omega
    let bK : OrthonormalBasis (Fin 2) ℝ K := stdOrthonormalBasis ℝ K |>.reindex (finCongr hfinK)
    let eK : K ≃L[ℝ] E2 := bK.repr.toContinuousLinearEquiv
    let π : E4 →L[ℝ] E2 := eK.toContinuousLinearMap.comp K.orthogonalProjectionOnto
    let G : E4 → E2 × E2 := fun y => (π (y - z), S.f y)
    let dG : E4 →L[ℝ] E2 × E2 := π.prod L
    have hdG_inj : Function.Injective dG := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hLv : L v = 0 := congrArg Prod.snd hv
      have hvK : v ∈ K := hLv
      have hproj : K.orthogonalProjectionOnto v = ⟨v, hvK⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hvK⟩
      have hπ0 : eK (K.orthogonalProjectionOnto v) = 0 := congrArg Prod.fst hv
      have h0 : K.orthogonalProjectionOnto v = 0 := eK.injective (hπ0.trans (map_zero eK).symm)
      exact congrArg Subtype.val (hproj.symm.trans h0)
    have hfin : Module.finrank ℝ E4 = Module.finrank ℝ (E2 × E2) := by
      simp [E4, E2, Module.finrank_prod]
    have hdG_bij : Function.Bijective dG.toLinearMap :=
      ⟨hdG_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hdG_inj⟩
    let dGe : E4 ≃L[ℝ] E2 × E2 :=
      (LinearEquiv.ofBijective dG.toLinearMap hdG_bij).toContinuousLinearEquiv
    have hstrict_f : HasStrictFDerivAt S.f L z :=
      hsmooth.hasStrictFDerivAt (hsmooth.differentiableAt (by simp)).hasFDerivAt (by simp)
    have hstrict_π : HasStrictFDerivAt (fun y => π (y - z)) π z := by
      have h1 : HasStrictFDerivAt (fun y : E4 => y - z) (ContinuousLinearMap.id ℝ E4) z :=
        (hasStrictFDerivAt_id z).sub_const z
      simpa using π.hasStrictFDerivAt.comp z h1
    have hstrict_G : HasStrictFDerivAt G (dGe : E4 →L[ℝ] E2 × E2) z := by
      have hcoe : (dGe : E4 →L[ℝ] E2 × E2) = dG := by ext v <;> rfl
      rw [hcoe]
      exact hstrict_π.prodMk hstrict_f
    let φ := hstrict_G.toOpenPartialHomeomorph G
    have hzφ : z ∈ φ.source := hstrict_G.mem_toOpenPartialHomeomorph_source
    have hGz : G z = (0, 0) := Prod.ext (by simp [G]) (hS.f_eq_zero z hz)
    have hφz : φ z = (0, 0) := hGz
    obtain ⟨U₀, hU₀_zeros, hU₀_open, hzU₀⟩ := _root_.eventually_nhds_iff.mp hzeros
    let U₁ : Set E4 := φ.source ∩ O ∩ U₀
    have hU₁_open : IsOpen U₁ := (φ.open_source.inter hO).inter hU₀_open
    have hzU₁ : z ∈ U₁ := ⟨⟨hzφ, hzO⟩, hzU₀⟩
    have hV_open : IsOpen (φ '' U₁) :=
      φ.isOpen_image_of_subset_source hU₁_open (inter_subset_left.trans inter_subset_left)
    have h0V : ((0 : E2), (0 : E2)) ∈ φ '' U₁ := ⟨z, hzU₁, hφz⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV_open (0, 0) h0V
    let B : Set (E2 × E2) := ball (0 : E2) ε ×ˢ ball (0 : E2) ε
    have hB_open : IsOpen B := isOpen_ball.prod isOpen_ball
    have hB_sub : B ⊆ φ '' U₁ := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      apply hεV
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨mem_ball.mp hu, mem_ball.mp hv⟩
    have hB_target : B ⊆ φ.target := by
      intro p hp
      obtain ⟨w, hwU₁, rfl⟩ := hB_sub hp
      exact φ.map_source hwU₁.1.1
    let W : Set E4 := φ.symm '' B
    have hW_open : IsOpen W := φ.symm.isOpen_image_of_subset_source hB_open hB_target
    have hzW : z ∈ W := ⟨(0, 0), ⟨mem_ball_self hε, mem_ball_self hε⟩, by
      rw [← hφz]; exact φ.left_inv hzφ⟩
    have hW_sub_U₁ : W ⊆ U₁ := by
      rintro _ ⟨p, hpB, rfl⟩
      obtain ⟨w, hwU₁, rfl⟩ := hB_sub hpB
      rwa [φ.left_inv hwU₁.1.1]
    have hW_sdiff : W \ S.carrier = φ.symm '' (ball (0 : E2) ε ×ˢ (ball (0 : E2) ε \ {0})) := by
      ext y
      constructor
      · rintro ⟨⟨p, hpB, rfl⟩, hyS⟩
        refine ⟨p, ⟨hpB.1, hpB.2, ?_⟩, rfl⟩
        intro hp2
        apply hyS
        have hwU₁ : φ.symm p ∈ U₁ := hW_sub_U₁ ⟨p, hpB, rfl⟩
        apply hU₀_zeros (φ.symm p) hwU₁.2
        have hright : φ (φ.symm p) = p := φ.right_inv (hB_target hpB)
        have hsnd := congrArg Prod.snd hright
        exact hsnd.trans hp2
      · rintro ⟨p, ⟨hp1, hp2, hp2_ne⟩, rfl⟩
        refine ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, fun hyS => hp2_ne ?_⟩
        have hright : φ (φ.symm p) = p := φ.right_inv (hB_target ⟨hp1, hp2⟩)
        exact (congrArg Prod.snd hright).symm.trans (hS.f_eq_zero _ hyS)
    have hconn_prod : IsConnected (ball (0 : E2) ε ×ˢ (ball (0 : E2) ε \ {0})) :=
      ⟨⟨((0 : E2), (isConnected_ball_sdiff_zero_E2 hε).nonempty.some),
          mem_ball_self hε, (isConnected_ball_sdiff_zero_E2 hε).nonempty.some_mem⟩,
        (convex_ball (0 : E2) ε).isPreconnected.prod
          (isConnected_ball_sdiff_zero_E2 hε).isPreconnected⟩
    have hcont : ContinuousOn φ.symm (ball (0 : E2) ε ×ˢ (ball (0 : E2) ε \ {0})) :=
      φ.continuousOn_symm.mono ((prod_mono subset_rfl sdiff_subset).trans hB_target)
    have hconn_W : IsConnected (W \ S.carrier) := by
      rw [hW_sdiff]
      exact hconn_prod.image φ.symm hcont
    exact ⟨W, hW_open, hzW, hW_sub_U₁.trans (inter_subset_left.trans inter_subset_right),
      hconn_W.isPreconnected, hconn_W.nonempty⟩
  have hne : S.carrierᶜ.Nonempty := by
    by_cases h0 : (0 : E4) ∈ S.carrier
    · obtain ⟨W, _, _, _, _, ⟨w, _, hwS⟩⟩ := hlocal 0 h0 univ isOpen_univ (mem_univ 0)
      exact ⟨w, hwS⟩
    · exact ⟨0, h0⟩
  exact ⟨hne, isPreconnected_compl_of_local_connected hS.isClosed hlocal⟩

end CodimTwoConnected

namespace Movie.SphericalCobordism

/-- For a nullary spherical cobordism, the surface avoids an open ball strictly containing
the closed ball of radius `1/2` (MWW l.1070–1076). -/
theorem exists_empty_inner_clearance {dst : FramedLink}
    (S : SphericalCobordism FramedLink.empty dst) :
    ∃ r : ℝ, 1 / 2 < r ∧ Disjoint S.filling.surface.carrier (ball (0 : E4) r) := by
  have hch_nhds : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
      S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y := S.input_chart
  obtain ⟨U₁, hU₁o, hU₁s, hU₁e⟩ := eventually_nhdsSet_iff_exists.mp hch_nhds
  obtain ⟨r₁, hr₁, hr₁s⟩ := exists_larger_ball hU₁o hU₁s
  have hcol : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
      S.filling.surface.f (S.filling.chart S.inputIndex y) = FramedLink.empty.f y ∧
        (1 ≤ ‖y‖ → (S.filling.chart S.inputIndex y ∈ S.filling.surface.carrier ↔ False)) := by
    have hlink : S.filling.link S.inputIndex = FramedLink.empty := S.link_eq_source S.inputIndex
    refine (S.filling.collar S.inputIndex).mono fun y hy => ?_
    rw [hlink] at hy
    exact ⟨hy.1, fun h1 => (hy.2 h1).trans (by simp [FramedLink.empty])⟩
  obtain ⟨U₂, hU₂o, hU₂s, hU₂e⟩ := eventually_nhdsSet_iff_exists.mp hcol
  obtain ⟨ε, hε, hεs⟩ :=
    (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open hU₂o hU₂s
  set ρ : ℝ := min r₁ (1 + ε / 2)
  have hρ1 : 1 < ρ := lt_min hr₁ (by linarith)
  refine ⟨ρ / 2, by linarith, disjoint_left.mpr fun z hz hzb => ?_⟩
  have hnz : ‖z‖ < ρ / 2 := mem_ball_zero_iff.mp hzb
  by_cases hlt : ‖z‖ < 1 / 2
  · have hy : ‖(2 : ℝ) • z‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hch : S.filling.chart S.inputIndex ((2 : ℝ) • z) = z := by
      have := hU₁e ((2 : ℝ) • z) (hr₁s (mem_ball_zero_iff.mpr (hy.trans hr₁)))
      rw [this, smul_smul]
      norm_num
    exact disjoint_left.mp S.filling.isFramedSurface.disjoint hz
      (mem_iUnion.mpr ⟨S.inputIndex, (2 : ℝ) • z, mem_ball_zero_iff.mpr hy, hch⟩)
  · push Not at hlt
    let y : E4 := (2 : ℝ) • z
    have hny1 : 1 ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hnyρ : ‖y‖ < ρ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hyr₁ : y ∈ ball (0 : E4) r₁ := mem_ball_zero_iff.mpr (hnyρ.trans_le (min_le_left _ _))
    have hch : S.filling.chart S.inputIndex y = z := by
      rw [hU₁e y (hr₁s hyr₁), show (1 / 2 : ℝ) • y = z by simp [y, smul_smul]]
    have hyU₂ : y ∈ U₂ := by
      refine hεs (mem_thickening_iff.mpr ⟨‖y‖⁻¹ • y, ?_, ?_⟩)
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (by linarith : ‖y‖ ≠ 0)]
      · rw [dist_eq_norm]
        have hsub : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hny1)),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith : ‖y‖ ≠ 0)]
        have : ρ ≤ 1 + ε / 2 := min_le_right _ _
        linarith
    exact ((hU₂e y hyU₂).2 hny1).mp (hch.symm ▸ hz)

/-- Cap off the empty incoming sphere of a nullary spherical cobordism to obtain a
nullary ball filling with the same framed surface (MWW l.1070–1076; F l.1294–1302). -/
def capEmpty {dst : FramedLink} (S : SphericalCobordism FramedLink.empty dst) :
    BallFilling (fun _ => Unit) dst where
  n := 0
  chart := Fin.elim0
  link := Fin.elim0
  label := Fin.elim0
  surface := S.filling.surface
  isBallChart i := i.elim0
  disjoint i := i.elim0
  isFramedSurface := by
    obtain ⟨r, hr, hclear⟩ := S.exists_empty_inner_clearance
    refine ⟨S.filling.isFramedSurface.isClosed, by simp, S.filling.isFramedSurface.f_eq_zero,
      S.filling.isFramedSurface.smooth, ?_, S.filling.isFramedSurface.submersion⟩
    have hopen : IsOpen (closedBall (0 : E4) (1 / 2))ᶜ := isClosed_closedBall.isOpen_compl
    have hsub : S.filling.surface.carrier ⊆ (closedBall (0 : E4) (1 / 2))ᶜ := fun x hx hxb =>
      disjoint_left.mp hclear hx (closedBall_subset_ball hr hxb)
    filter_upwards [S.filling.isFramedSurface.zeros, hopen.mem_nhdsSet.mpr hsub] with x hz hx h0
    rcases hz h0 with h | h
    · exact .inl h
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp h
      have hi : i = S.inputIndex := Fin.ext (by have := i.isLt; have := S.one; omega)
      subst hi
      have hch : S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y :=
        S.input_chart.self_of_nhdsSet y (ball_subset_closedBall hy)
      exfalso
      apply hx
      rw [hch, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
      linarith
  collar i := i.elim0
  end_eq := S.filling.end_eq

/-- Substituting the empty ball into a nullary spherical cobordism yields `capEmpty`
(with arbitrary label family `H`) in graft order (MWW l.1070–1076; F l.1294–1302). -/
theorem capEmpty_isOrderedSubst {H : FramedLink → Type} {dst : FramedLink}
    (S : SphericalCobordism FramedLink.empty dst) (v : H FramedLink.empty) :
    (S.labelled v).IsOrderedSubst S.inputIndex (Filling.emptyBall H)
      ({ S.capEmpty with label := fun i => i.elim0 } : BallFilling H dst) := by
  let hE : IsEmpty {j : Fin (S.labelled v).n // j ≠ S.inputIndex} :=
    ⟨fun j => j.property (Fin.ext (by
      have h1 := j.val.isLt
      have h2 : (S.labelled v).n = 1 := S.one
      have h3 : (S.inputIndex : Fin S.filling.n).val = 0 := rfl
      omega))⟩
  let e : Fin 0 ≃ {j : Fin (S.labelled v).n // j ≠ S.inputIndex} ⊕ Fin 0 :=
    Equiv.equivOfIsEmpty _ _
  refine ⟨e, fun i => i.elim0, fun j => hE.elim j, fun j => j.elim0, ?_, ?_, ?_⟩
  · simp [capEmpty, labelled, Filling.emptyBall, Filling.empty, SurfaceData.empty]
  · exact Eventually.of_forall fun _ => rfl
  · simp [Filling.emptyBall, Filling.empty, SurfaceData.empty]

/-- A nullary spherical cobordism presents a nullary filling `F` if and only if its
capped-off nullary filling `S.capEmpty` is ambiently isotopic to `F.geometry`
(MWW l.1070–1076; F l.1294–1302). -/
theorem presentsBall_empty_iff {n : ℕ} {dst : FramedLink}
    (S : SphericalCobordism FramedLink.empty dst)
    (F : BallFilling (fun _ => Option (Fin n)) dst) :
    S.presentsBall (Filling.emptyBall (fun _ => Option (Fin n))) F ↔
      S.capEmpty.Isotopic F.geometry := by
  constructor
  · rintro ⟨G, hsubst, hG⟩
    have hsubst' : (S.labelled (H := fun _ => Option (Fin n)) none).IsSubst S.inputIndex
        (Filling.emptyBall (fun _ => Option (Fin n))) G := by
      obtain ⟨⟨N, chart, link, label, surface, hb, hd, hf, hc, he⟩, one, input, ic, iu⟩ := S
      dsimp only at one input hsubst
      subst one
      have hlink : link = fun _ => FramedLink.empty := funext fun i =>
        (congrArg link (Subsingleton.elim i ⟨0, by decide⟩)).trans input
      subst hlink
      exact hsubst
    have hcap : (S.labelled (H := fun _ => Option (Fin n)) none).IsSubst S.inputIndex
        (Filling.emptyBall (fun _ => Option (Fin n)))
        ({ S.capEmpty with label := fun i => i.elim0 } :
          BallFilling (fun _ => Option (Fin n)) dst) :=
      (S.capEmpty_isOrderedSubst (H := fun _ => Option (Fin n)) none).imp fun _ h => h.2
    have hiso : ({ S.capEmpty with label := fun i => i.elim0 } :
        BallFilling (fun _ => Option (Fin n)) dst).Isotopic F :=
      (Filling.IsSubst.isotopic_of_same_args hcap hsubst').trans hG
    obtain ⟨Φ, e, hm⟩ := hiso
    exact ⟨Φ, e, hm.mapLabels (fun _ _ => ())⟩
  · intro hiso
    obtain ⟨Φ, e, hm⟩ := hiso
    have hGF : ({ S.capEmpty with label := fun i => i.elim0 } :
        BallFilling (fun _ => Option (Fin n)) dst).Isotopic F := by
      refine ⟨Φ, e, hm.1, fun i => i.elim0, fun i => i.elim0, hm.2.2.2.1, hm.2.2.2.2⟩
    exact presentsBall_of_labelledSubst S _ F
      ({ S.capEmpty with label := fun i => i.elim0 } : BallFilling (fun _ => Option (Fin n)) dst)
      ((S.capEmpty_isOrderedSubst (H := fun _ => Option (Fin n)) none).imp fun _ h => h.2) hGF

/-- A one-input spherical cobordism presents a tagged one-input ball filling `B` via the
radial split ball if and only if `S.filling` is ambiently isotopic to `B`
(MWW l.1045–1076; F l.203–207, 1294–1302). -/
theorem presentsBall_radial_iff {dst : FramedLink}
    (B : BallFilling (fun _ => Unit) dst) (hn : B.n = 1)
    (S : SphericalCobordism (B.link ⟨0, by omega⟩) dst) :
    S.presentsBall
      ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
        (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
      { B with label := fun i => some i } ↔ S.filling.Isotopic B := by
  let i₀ : Fin B.n := ⟨0, by omega⟩
  let inner : BallFilling (fun _ => Option (Fin B.n)) (B.link i₀) :=
    (SphericalCobordism.radial (B.link i₀)).labelled (some i₀)
  let target : BallFilling (fun _ => Option (Fin B.n)) dst := { B with label := fun i => some i }
  have hS_fill : (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).geometry.Isotopic
      S.filling := by
    refine ⟨Diffeotopy.refl (𝓡 4) ∞ E4, Equiv.refl _,
      ⟨∅, isCompact_empty, fun _ _ _ => Diffeotopy.refl_apply _⟩, fun i => ?_,
      fun _ => Eventually.of_forall fun _ => by
        simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq]; rfl,
      by simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, image_id]; rfl,
      Eventually.of_forall fun _ => by
        simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq]; rfl⟩
    exact Sigma.ext (S.link_eq_source i) (heq_of_eq rfl)
  constructor
  · rintro ⟨G₁, hsubst₁, hG₁⟩
    have hsubst₁' : (S.labelled (H := fun _ => Option (Fin B.n)) none).IsSubst
        S.inputIndex inner G₁ := by
      obtain ⟨⟨N, chart, link, label, surface, hb, hd, hf, hc, he⟩, one, input, ic, iu⟩ := S
      dsimp only at one input hsubst₁
      subst one
      have hlink : link = fun _ => B.link i₀ := funext fun i =>
        (congrArg link (Subsingleton.elim i ⟨0, by decide⟩)).trans input
      subst hlink
      exact hsubst₁
    obtain ⟨G₂, hsubst₂, hG₂⟩ :=
      S.exists_radial_collar_subst (H := fun _ => Option (Fin B.n)) (some i₀) none
    have h12 : G₂.Isotopic G₁ :=
      Filling.IsSubst.isotopic_of_same_args (hsubst₂.imp fun _ h => h.2) hsubst₁'
    have hlab : (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).Isotopic target :=
      (hG₂.symm.trans h12).trans hG₁
    obtain ⟨Φ, e, hm⟩ := hlab
    have hgeom : (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).geometry.Isotopic B :=
      ⟨Φ, e, hm.mapLabels (fun _ _ => ())⟩
    exact hS_fill.symm.trans hgeom
  · intro hiso
    obtain ⟨Φ, e, hm⟩ := hS_fill.trans hiso
    have htag : ∀ i, target.tag (e i) =
        (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).tag i := fun i => by
      have hfst : target.link (e i) =
          (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).link i :=
        congrArg Sigma.fst (hm.2.1 i)
      have hei : e i = i₀ := Fin.ext (by have := (e i).isLt; omega)
      exact Sigma.ext hfst (by
        change HEq (some (e i)) (some i₀)
        rw [hei])
    have hlab : (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).Isotopic target :=
      ⟨Φ, e, hm.1, htag, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    obtain ⟨G, hsubst, hG⟩ :=
      S.exists_radial_collar_subst (H := fun _ => Option (Fin B.n)) (some i₀) none
    exact presentsBall_of_labelledSubst S inner target G (hsubst.imp fun _ h => h.2)
      (hG.trans hlab)

/-- **Nullary cap-isotopy equals filling-isotopy** (MWW l.1070–1076; F l.582–601):
two nullary spherical cobordisms have ambiently isotopic capped-off nullary fillings if and
only if their one-input punctured fillings are ambiently isotopic. -/
theorem capEmpty_isotopic_iff_filling_isotopic {dst : FramedLink}
    (S₁ S₂ : SphericalCobordism FramedLink.empty dst) :
    S₁.capEmpty.Isotopic S₂.capEmpty ↔ S₁.filling.Isotopic S₂.filling := by
  constructor
  · intro hiso
    obtain ⟨Φ, _, ⟨K₁, hK₁, hfix₁⟩, _, _, hcar₁, hgerm₁⟩ := hiso
    change S₂.filling.surface.carrier = Φ.final '' S₁.filling.surface.carrier at hcar₁
    change ∀ᶠ x in 𝓝ˢ S₁.filling.surface.carrier,
      S₂.filling.surface.f (Φ.final x) = S₁.filling.surface.f x at hgerm₁
    have hU_open : IsOpen S₂.filling.surface.carrierᶜ :=
      S₂.filling.isFramedSurface.isClosed.isOpen_compl
    have hfs₂ : IsFramedSurface S₂.filling.surface ∅ := by
      have h := S₂.capEmpty.isFramedSurface
      simpa [capEmpty] using h
    have hU_conn : IsPreconnected S₂.filling.surface.carrierᶜ :=
      (isConnected_compl_of_isFramedSurface_empty hfs₂).isPreconnected
    obtain ⟨r₁, hr₁, hclear₁⟩ := S₁.exists_empty_inner_clearance
    obtain ⟨r₂, hr₂, hclear₂⟩ := S₂.exists_empty_inner_clearance
    obtain ⟨U₁, hU₁o, hU₁s, hU₁e⟩ := eventually_nhdsSet_iff_exists.mp S₁.input_chart
    obtain ⟨s₁, hs₁, hs₁s⟩ := exists_larger_ball hU₁o hU₁s
    obtain ⟨U₂, hU₂o, hU₂s, hU₂e⟩ := eventually_nhdsSet_iff_exists.mp S₂.input_chart
    obtain ⟨s₂, hs₂, hs₂s⟩ := exists_larger_ball hU₂o hU₂s
    set r : ℝ := min (min (2 * r₁) (2 * r₂)) (min s₁ s₂)
    have hr1 : 1 < r := lt_min (lt_min (by linarith) (by linarith)) (lt_min hs₁ hs₂)
    have hr0 : 0 < r := zero_lt_one.trans hr1
    let ρ := OpenPartialHomeomorph.univBall (0 : E4) r
    have hρ_local : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ρ := fun y =>
      isLocalDiffeomorphAt_of_eqOn
        (Φ := PartialDiffeomorph.ofOpenPartialHomeomorph (n := ∞) ρ
          OpenPartialHomeomorph.contDiff_univBall.contDiffOn
          (by simpa [ρ, OpenPartialHomeomorph.univBall_target _ hr0] using
            (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : E4)) (r := r))))
        (by simp [ρ]) (fun _ _ => by
          rw [PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv]
          rfl)
    have hρ_mem (y : E4) : ρ y ∈ ball (0 : E4) r := by
      simpa [ρ, OpenPartialHomeomorph.univBall_target _ hr0] using
        ρ.map_source (by simp [ρ] : y ∈ ρ.source)
    have hρ_openEmb : IsOpenEmbedding ρ := ρ.isOpenEmbedding (by simp [ρ])
    let β₂ : E4 → E4 := fun y => (1 / 2 : ℝ) • y
    have hβ₂_local : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ β₂ :=
      (scaleDiffeo (1 / 2) (by norm_num)).isLocalDiffeomorph
    have hf_local : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (Φ.final ∘ β₂ ∘ ρ) := fun y =>
      ((hρ_local y).comp (hg := hβ₂_local (ρ y))).comp
        (hg := Φ.final.isLocalDiffeomorph (β₂ (ρ y)))
    have hf_openEmb : IsOpenEmbedding (Φ.final ∘ β₂ ∘ ρ) :=
      hf_local.isLocalHomeomorph.isOpenEmbedding_of_injective fun y z hyz =>
        hρ_openEmb.injective ((scaleDiffeo (1 / 2) (by norm_num)).injective
          (Φ.final.injective hyz))
    let f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 E4 :=
      SmoothEmbedding.ofIsSmoothEmbedding (Φ.final ∘ β₂ ∘ ρ)
        ⟨isImmersion_isLocalDiffeomorphAt_comp (f := id) hf_local Manifold.IsImmersion.id,
          hf_openEmb.isEmbedding⟩
    have hg_local : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (β₂ ∘ ρ) := fun y =>
      (hρ_local y).comp (hg := hβ₂_local (ρ y))
    have hg_openEmb : IsOpenEmbedding (β₂ ∘ ρ) :=
      hg_local.isLocalHomeomorph.isOpenEmbedding_of_injective fun y z hyz =>
        hρ_openEmb.injective ((scaleDiffeo (1 / 2) (by norm_num)).injective hyz)
    let g : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 E4 :=
      SmoothEmbedding.ofIsSmoothEmbedding (β₂ ∘ ρ)
        ⟨isImmersion_isLocalDiffeomorphAt_comp (f := id) hg_local Manifold.IsImmersion.id,
          hg_openEmb.isEmbedding⟩
    have hf_coe : (f : E4 → E4) = Φ.final ∘ β₂ ∘ ρ := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
    have hg_coe : (g : E4 → E4) = β₂ ∘ ρ := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
    have hfU : range f ⊆ S₂.filling.surface.carrierᶜ := by
      rintro _ ⟨y, rfl⟩
      rw [hf_coe, Function.comp_apply, Function.comp_apply]
      intro hmem
      have hcar' : S₂.filling.surface.carrier = Φ.final '' S₁.filling.surface.carrier := hcar₁
      rw [hcar'] at hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      have hw_eq : w = β₂ (ρ y) := Φ.final.injective hweq
      rw [hw_eq] at hw
      have hny : ‖ρ y‖ < r := mem_ball_zero_iff.mp (hρ_mem y)
      have hr_le : r ≤ 2 * r₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hnb : ‖β₂ (ρ y)‖ < r₁ := by
        change ‖(1 / 2 : ℝ) • ρ y‖ < r₁
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      exact disjoint_left.mp hclear₁ hw (mem_ball_zero_iff.mpr hnb)
    have hgU : range g ⊆ S₂.filling.surface.carrierᶜ := by
      rintro _ ⟨y, rfl⟩
      rw [hg_coe, Function.comp_apply]
      have hny : ‖ρ y‖ < r := mem_ball_zero_iff.mp (hρ_mem y)
      have hr_le : r ≤ 2 * r₂ := (min_le_left _ _).trans (min_le_right _ _)
      have hnb : ‖β₂ (ρ y)‖ < r₂ := by
        change ‖(1 / 2 : ℝ) • ρ y‖ < r₂
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      exact fun hw => disjoint_left.mp hclear₂ hw (mem_ball_zero_iff.mpr hnb)
    have hρ_cont : ContMDiff (𝓡 4) (𝓡 4) 1 ρ := hρ_local.contMDiff.of_le (by simp)
    have hρ_inv : ∀ y, (mfderiv (𝓡 4) (𝓡 4) ρ y).IsInvertible := fun y =>
      (hρ_local y).isInvertible_mfderiv (by simp)
    let oρ := stdOrientation.pullback hρ_cont hρ_inv stdOrientation.card_eq
    have hρ_op : oρ.IsOrientationPreservingAt stdOrientation ρ 0 :=
      Manifold.Orientation.isOrientationPreservingAt_pullback stdOrientation hρ_cont hρ_inv
        stdOrientation.card_eq 0
    have hg_op : oρ.IsOrientationPreservingAt stdOrientation g 0 := by
      rw [hg_coe]
      exact (isOrientationPreservingAt_scaleDiffeo (1 / 2) (by norm_num) (ρ 0)).comp hρ_op
    have hf_op : oρ.IsOrientationPreservingAt stdOrientation f 0 := by
      rw [hf_coe, ← hg_coe]
      exact (Φ.isOrientationPreservingAt_final (by simp) stdOrientation (g 0)).comp hg_op
    set r₀ : ℝ := (1 + r) / 2 with hr₀_def
    have hr₀1 : 1 < r₀ := by linarith
    have hr₀r : r₀ < r := by linarith
    let A : Set E4 := ρ.symm '' closedBall (0 : E4) r₀
    have hA : IsCompact A :=
      (isCompact_closedBall (0 : E4) r₀).image_of_continuousOn
        ((OpenPartialHomeomorph.continuousOn_univBall_symm (0 : E4) r).mono
          (closedBall_subset_ball hr₀r))
    obtain ⟨Ψ, K₂, hK₂, hK₂U, hfix₂, hΨ⟩ :=
      SmoothEmbedding.exists_diffeotopy_eqOn_of_isOrientationPreservingAt_of_range_subset
        hU_open hU_conn f g hfU hgU oρ stdOrientation hf_op hg_op hA
    let e : Fin S₁.filling.n ≃ Fin S₂.filling.n := finCongr (S₁.one.trans S₂.one.symm)
    have hΨ_fix_surf : ∀ᶠ x in 𝓝ˢ S₂.filling.surface.carrier, Ψ.final x = x := by
      have hopen : IsOpen K₂ᶜ := hK₂.isClosed.isOpen_compl
      have hsub : S₂.filling.surface.carrier ⊆ K₂ᶜ := fun x hx hxK => hK₂U hxK hx
      exact eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun x hx =>
        (Ψ.final_apply x).trans (hfix₂ 1 x hx)
    refine ⟨Φ.trans Ψ, e, ⟨K₁ ∪ K₂, hK₁.union hK₂, fun t x hx => ?_⟩, fun i => ?_, fun i => ?_,
      ?_, ?_⟩
    · rw [mem_union, not_or] at hx
      simp only [Diffeotopy.trans_apply, hfix₁ t x hx.1, hfix₂ t x hx.2]
    · exact Sigma.ext ((S₂.link_eq_source (e i)).trans (S₁.link_eq_source i).symm)
        (heq_of_eq (Subsingleton.elim _ _))
    · have hi : i = S₁.inputIndex := Fin.ext (by have := i.isLt; have := S₁.one; omega)
      have hei : e i = S₂.inputIndex := Fin.ext (by have := (e i).isLt; have := S₂.one; omega)
      rw [hei, hi]
      have hball : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), y ∈ ball (0 : E4) r₀ :=
        isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball hr₀1)
      filter_upwards [S₁.input_chart, S₂.input_chart, hball] with y hch₁ hch₂ hy
      have hyc : y ∈ closedBall (0 : E4) r₀ := ball_subset_closedBall hy
      have hyt : y ∈ ρ.target := by
        simpa [ρ, OpenPartialHomeomorph.univBall_target _ hr0] using
          closedBall_subset_ball hr₀r hyc
      have hEq := hΨ ⟨y, hyc, rfl⟩
      simp only [Function.comp_apply, hf_coe, hg_coe, β₂, ρ.right_inv hyt] at hEq
      change S₁.filling.chart S₁.inputIndex y = (1 / 2 : ℝ) • y at hch₁
      change S₂.filling.chart S₂.inputIndex y = (1 / 2 : ℝ) • y at hch₂
      rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply, hch₁, hch₂]
      exact hEq.symm
    · rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, image_comp, ← hcar₁]
      exact ((image_congr (g := id) fun x hx =>
        hΨ_fix_surf.self_of_nhdsSet x hx).trans (image_id _)).symm
    · have hpull : ∀ᶠ x in 𝓝ˢ S₁.filling.surface.carrier,
          Ψ.final (Φ.final x) = Φ.final x := by
        have h := eventually_nhdsSet_image_symm Φ.final.toHomeomorph.symm (hcar₁ ▸ hΨ_fix_surf)
        have himg : Φ.final.toHomeomorph.symm '' (Φ.final '' S₁.filling.surface.carrier) =
            S₁.filling.surface.carrier := by
          rw [image_image]
          simp only [Diffeomorph.coe_toHomeomorph_symm, Diffeomorph.symm_apply_apply, image_id']
        rw [himg] at h
        exact h.mono fun x hx => by
          simpa only [Homeomorph.symm_symm, Diffeomorph.coe_toHomeomorph] using hx
      filter_upwards [hpull, hgerm₁] with x hx₁ hx₂
      rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply, hx₁]
      exact hx₂
  · rintro ⟨Φ, _, hsupp, _, _, hcar, hgerm⟩
    exact ⟨Φ, Equiv.refl _, hsupp, fun i => i.elim0, fun i => i.elim0, hcar, hgerm⟩

/-- Two nullary spherical cobordisms presenting the same nullary ball filling have
ambiently isotopic punctured fillings (MWW l.1070–1076; F l.1294–1302). -/
theorem presentsBall_empty_filling_isotopic {n : ℕ} {dst : FramedLink}
    {S₁ S₂ : SphericalCobordism FramedLink.empty dst}
    {F : BallFilling (fun _ => Option (Fin n)) dst}
    (h₁ : S₁.presentsBall (Filling.emptyBall (fun _ => Option (Fin n))) F)
    (h₂ : S₂.presentsBall (Filling.emptyBall (fun _ => Option (Fin n))) F) :
    S₁.filling.Isotopic S₂.filling :=
  (capEmpty_isotopic_iff_filling_isotopic S₁ S₂).mp
    (((presentsBall_empty_iff S₁ F).mp h₁).trans
      ((presentsBall_empty_iff S₂ F).mp h₂).symm)

/-- Two one-input spherical cobordisms presenting the same tagged one-input ball filling
have ambiently isotopic fillings (MWW l.1045–1076; F l.1294–1302). -/
theorem presentsBall_radial_filling_isotopic {dst : FramedLink}
    {B : BallFilling (fun _ => Unit) dst} (hn : B.n = 1)
    {S₁ S₂ : SphericalCobordism (B.link ⟨0, by omega⟩) dst}
    (h₁ : S₁.presentsBall
      ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
        (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
      { B with label := fun i => some i })
    (h₂ : S₂.presentsBall
      ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
        (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
      { B with label := fun i => some i }) :
    S₁.filling.Isotopic S₂.filling :=
  ((presentsBall_radial_iff B hn S₁).mp h₁).trans ((presentsBall_radial_iff B hn S₂).mp h₂).symm

end Movie.SphericalCobordism

/-! ### Section 4: Radial flows, unit-ball isotopy compression, substitution congruence,
radial fillings, and canonical spherical cobordism composition -/

section RadialCompression

/-- Smooth radial cutoff equal to `1` on `(-∞, a₁²]` and `0` on `[b², ∞)`. -/
def rCutoff (a₁ b s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2))

theorem contDiff_rCutoff (a₁ b : ℝ) : ContDiff ℝ ∞ (rCutoff a₁ b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem rCutoff_nonneg (a₁ b s : ℝ) : 0 ≤ rCutoff a₁ b s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem rCutoff_eq_one_of_le {a₁ b s : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hs : s ≤ a₁ ^ 2) : rCutoff a₁ b s = 1 := by
  have hden : 0 < b ^ 2 - a₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hb)
  have hle : (s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hden.le
  simp [rCutoff, Real.smoothTransition.zero_of_nonpos hle]

theorem rCutoff_eq_zero_of_ge {a₁ b s : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hs : b ^ 2 ≤ s) : rCutoff a₁ b s = 0 := by
  have hden : 0 < b ^ 2 - a₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hb)
  have hge : 1 ≤ (s - a₁ ^ 2) / (b ^ 2 - a₁ ^ 2) := (one_le_div hden).mpr (by linarith)
  simp [rCutoff, Real.smoothTransition.one_of_one_le hge]

/-- Compactly supported radial contraction vector field on `E4`. -/
def rField (a₁ b c : ℝ) (y : E4) : E4 :=
  -(c * rCutoff a₁ b (‖y‖ ^ 2)) • y

/-- Scalar radial speed field associated to `rField`. -/
def rScalarField (a₁ b c : ℝ) (s : ℝ) : ℝ :=
  -(c * rCutoff a₁ b (s ^ 2)) * s

theorem contMDiff_rField (a₁ b c : ℝ) :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun y : E4 => (⟨y, rField a₁ b c y⟩ : TangentBundle (𝓡 4) E4)) :=
  (contMDiff_vectorSpace_iff_contDiff (V := rField a₁ b c)).mpr
    (((contDiff_const.mul ((contDiff_rCutoff a₁ b).comp
      (contDiff_norm_sq ℝ))).neg).smul contDiff_id)

theorem contMDiff_rScalarField (a₁ b c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s : ℝ => (⟨s, rScalarField a₁ b c s⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
  (contMDiff_vectorSpace_iff_contDiff (V := rScalarField a₁ b c)).mpr
    (((contDiff_const.mul ((contDiff_rCutoff a₁ b).comp
      (contDiff_id.pow 2))).neg).mul contDiff_id)

theorem rField_eq_zero_of_ge {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {y : E4} (hy : b ≤ ‖y‖) : rField a₁ b c y = 0 := by
  have hsq : b ^ 2 ≤ ‖y‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hy
  simp [rField, rCutoff_eq_zero_of_ge ha₁ hb hsq]

theorem rScalarField_eq_zero_of_abs_ge {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {s : ℝ} (hs : b ≤ |s|) : rScalarField a₁ b c s = 0 := by
  have hsq : b ^ 2 ≤ s ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg s]) hs
  simp [rScalarField, rCutoff_eq_zero_of_ge ha₁ hb hsq]

theorem isComplete_rField {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    IsCompleteVectorField (I := 𝓡 4) (rField a₁ b c) :=
  isCompleteVectorField_of_isCompact_of_eq_zero_off
    ((contMDiff_rField a₁ b c).of_le (by simp))
    (isCompact_closedBall (0 : E4) b) fun _ hy =>
      rField_eq_zero_of_ge ha₁ hb (le_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))

theorem isComplete_rScalarField {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) :
    IsCompleteVectorField (I := 𝓘(ℝ, ℝ)) (rScalarField a₁ b c) :=
  isCompleteVectorField_of_isCompact_of_eq_zero_off
    ((contMDiff_rScalarField a₁ b c).of_le (by simp))
    (isCompact_closedBall (0 : ℝ) b) fun _ hs =>
      rScalarField_eq_zero_of_abs_ge ha₁ hb
        (le_of_not_ge fun h => hs (by simpa [mem_closedBall, Real.dist_eq] using h))

/-- Compactly supported radial contraction diffeotopy of `E4` supported inside
`closedBall 0 b`, acting by linear scaling `y ↦ exp (-c) • y` inside `ball 0 a₁`. -/
def rContract {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b) : Diffeotopy (𝓡 4) ∞ E4 :=
  globalFlowDiffeotopy le_top (contMDiff_rField a₁ b c) (isComplete_rField ha₁ hb) 1

theorem rContract_eq_self {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (t : unitInterval) {y : E4} (hy : b ≤ ‖y‖) :
    rContract (c := c) ha₁ hb (t, y) = y :=
  globalFlowDiffeotopy_apply_of_eq_zero le_top (contMDiff_rField a₁ b c)
    (isComplete_rField ha₁ hb) 1 (rField_eq_zero_of_ge ha₁ hb hy) t

private theorem rContract_final_symm_eq_self {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    {y : E4} (hy : b ≤ ‖y‖) : (rContract (c := c) ha₁ hb).final.symm y = y := by
  let Φ := rContract (c := c) ha₁ hb
  have h1 : Φ.final y = y := (Φ.final_apply y).trans (rContract_eq_self ha₁ hb 1 hy)
  exact (congrArg Φ.final.symm h1).symm.trans (Φ.final.symm_apply_apply y)

private theorem rContract_final_symm_radial {a₁ b c : ℝ} (ha₁ : 0 < a₁) (hb : a₁ < b)
    (hc : 0 < c) {y : E4} (hy : y ≠ 0) :
    ∃ r : ℝ, 1 ≤ r ∧ (rContract (c := c) ha₁ hb).final.symm y = r • y := by
  have hv : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      (fun z : E4 => (⟨z, rField a₁ b c z⟩ : TangentBundle (𝓡 4) E4)) :=
    (contMDiff_rField a₁ b c).of_le (by simp)
  have hw : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
      (fun s : ℝ => (⟨s, rScalarField a₁ b c s⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_rScalarField a₁ b c).of_le (by simp)
  have hcv := isComplete_rField (c := c) ha₁ hb
  have hcw := isComplete_rScalarField (c := c) ha₁ hb
  let ψ := globalFlow (rScalarField a₁ b c) hw hcw
  have hψ0 (t : ℝ) : ψ t 0 = 0 :=
    globalFlow_eq_of_isMIntegralCurve hw hcw
      (isMIntegralCurve_const (by simp [rScalarField] : rScalarField a₁ b c 0 = 0)) t
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let α : ℝ → ℝ := fun t => ψ t ‖y‖
  have hα_cont : Continuous α := ψ.continuous continuous_id continuous_const
  have hα_ne_zero (t : ℝ) : α t ≠ 0 := by
    intro h0
    have hback := congrArg (ψ (-t)) (h0.trans (hψ0 t).symm)
    simp only [α, ← ψ.map_add, neg_add_cancel, ψ.map_zero] at hback
    exact hynorm.ne' hback
  have hα_pos (t : ℝ) : 0 < α t := by
    by_contra hle
    push Not at hle
    have hlt : α t < 0 := lt_of_le_of_ne hle (hα_ne_zero t)
    rcases le_total t 0 with ht | ht
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc ht hα_cont.continuousOn
        ⟨hlt.le, (by simp [α] : (0 : ℝ) ≤ α 0)⟩
      exact hα_ne_zero u hu
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc' ht hα_cont.continuousOn
        ⟨hlt.le, (by simp [α] : (0 : ℝ) ≤ α 0)⟩
      exact hα_ne_zero u hu
  have hα_deriv (t : ℝ) : HasDerivAt α (rScalarField a₁ b c (α t)) t := by
    have hm := isMIntegralCurve_globalFlow hw hcw ‖y‖ t
    exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp hm)
  have hα_anti : Antitone α := by
    refine antitone_of_deriv_nonpos (fun t => (hα_deriv t).differentiableAt) fun t => ?_
    rw [(hα_deriv t).deriv]
    have hnonneg : 0 ≤ c * rCutoff a₁ b (α t ^ 2) * α t :=
      mul_nonneg (mul_nonneg hc.le (rCutoff_nonneg a₁ b _)) (hα_pos t).le
    simpa [rScalarField, neg_mul] using neg_nonpos.mpr hnonneg
  let u : E4 := ‖y‖⁻¹ • y
  have hunorm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hynorm.ne']
  let γ : ℝ → E4 := fun t => α t • u
  have hγ0 : γ 0 = y := by simp [γ, α, u, smul_smul, mul_inv_cancel₀ hynorm.ne']
  have hγ_curve : IsMIntegralCurve (I := 𝓡 4) γ (rField a₁ b c) := by
    intro t
    have hd : HasDerivAt γ (rScalarField a₁ b c (α t) • u) t := (hα_deriv t).smul_const u
    have heq : rScalarField a₁ b c (α t) • u = rField a₁ b c (γ t) := by
      have hgn : ‖γ t‖ = α t := by
        rw [norm_smul, Real.norm_of_nonneg (hα_pos t).le, hunorm, mul_one]
      simp only [rScalarField, rField, γ, hgn, smul_smul]
    exact (hd.congr_deriv heq).hasFDerivAt.hasMFDerivAt
  have hflow : globalFlow (rField a₁ b c) hv hcv (-1) y = γ (-1) := by
    have h := globalFlow_eq_of_isMIntegralCurve hv hcv hγ_curve (-1)
    simpa only [hγ0] using h
  have hsymm : (rContract (c := c) ha₁ hb).final.symm y =
      maximalIntegralCurve (I := 𝓡 4) (rField a₁ b c) y (-1) := by
    let Φ := rContract (c := c) ha₁ hb
    have h1 := globalFlowDiffeotopy_toDiffeomorph_symm_apply (I := 𝓡 4) le_top
      (contMDiff_rField a₁ b c) (isComplete_rField ha₁ hb) 1 (1, y)
    rw [← Φ.final_symm, Φ.symm.final_apply, Φ.symm_apply]
    simpa [Φ, rContract] using congrArg Prod.snd h1
  refine ⟨α (-1) / ‖y‖,
    (one_le_div hynorm).mpr (by simpa [α] using hα_anti (by norm_num : (-1 : ℝ) ≤ 0)), ?_⟩
  rw [hsymm, ← globalFlow_apply hv hcv, hflow]
  simp [γ, u, div_eq_mul_inv, smul_smul]

private theorem rContract_final_of_le {a a₁ b c : ℝ} (ha : 0 < a) (ha₁ : a < a₁)
    (hb : a₁ < b) (hc : 0 < c) {y : E4} (hy : ‖y‖ ≤ a) :
    (rContract (c := c) (ha.trans ha₁) hb).final y = Real.exp (-c) • y := by
  have hv : ContMDiff (𝓡 4) (𝓡 4).tangent 1
      (fun z : E4 => (⟨z, rField a₁ b c z⟩ : TangentBundle (𝓡 4) E4)) :=
    (contMDiff_rField a₁ b c).of_le (by simp)
  let ε : ℝ := Real.log (a₁ / a) / (2 * c)
  have hε : 0 < ε := div_pos (Real.log_pos ((one_lt_div ha).mpr ha₁)) (by positivity)
  let γ : ℝ → E4 := fun t => Real.exp (-c * t) • y
  have hγ_curve : IsMIntegralCurveOn (I := 𝓡 4) γ (rField a₁ b c) (Ioo (-ε) 2) := by
    intro t ht
    have hnorm : ‖γ t‖ ≤ a₁ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hct : -c * t ≤ Real.log (a₁ / a) / 2 := by
        have ht1 : -ε < t := ht.1
        have : -c * t < c * ε := by nlinarith
        have hce : c * ε = Real.log (a₁ / a) / 2 := by dsimp [ε]; field_simp [hc.ne']
        linarith
      have hexp : Real.exp (-c * t) ≤ a₁ / a :=
        (Real.exp_le_exp.mpr (by linarith [Real.log_pos ((one_lt_div ha).mpr ha₁)])).trans_eq
          (Real.exp_log (div_pos (ha.trans ha₁) ha))
      calc Real.exp (-c * t) * ‖y‖ ≤ (a₁ / a) * a :=
            mul_le_mul hexp hy (norm_nonneg y) (div_pos (ha.trans ha₁) ha).le
        _ = a₁ := div_mul_cancel₀ a₁ ha.ne'
    have hcut : rCutoff a₁ b (‖γ t‖ ^ 2) = 1 :=
      rCutoff_eq_one_of_le (ha.trans ha₁) hb
        (sq_le_sq' (by linarith [norm_nonneg (γ t), ha.trans ha₁]) hnorm)
    have hd : HasDerivAt γ ((-c * Real.exp (-c * t)) • y) t := by
      have h1 : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      exact (h1.smul_const y).congr_deriv (by ring_nf)
    have heq : (-c * Real.exp (-c * t)) • y = rField a₁ b c (γ t) := by
      rw [rField, hcut]; simp [γ, smul_smul]
    exact (hd.congr_deriv heq).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have heq := hγ_curve.eqOn_maximalIntegralCurve hv ⟨neg_lt_zero.mpr hε, by norm_num⟩
    (x := y) (by simp [γ]) ⟨(neg_lt_zero.mpr hε).trans zero_lt_one, by norm_num⟩
  have happly := globalFlowDiffeotopy_apply (I := 𝓡 4) le_top (contMDiff_rField a₁ b c)
    (isComplete_rField (ha₁ := ha.trans ha₁) hb) 1 (1, y)
  rw [Diffeotopy.final_apply]
  exact happly.trans (by simpa [γ] using heq)

private theorem rContract_final_symm_of_le {a a₁ b c : ℝ} (ha : 0 < a) (ha₁ : a < a₁)
    (hb : a₁ < b) (hc : 0 < c) {z : E4} (hz : ‖z‖ ≤ Real.exp (-c) * a) :
    (rContract (c := c) (ha.trans ha₁) hb).final.symm z = Real.exp c • z := by
  let Φ := rContract (c := c) (ha.trans ha₁) hb
  have hnorm : ‖Real.exp c • z‖ ≤ a := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := mul_le_mul_of_nonneg_left hz (Real.exp_pos c).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
    exact h1
  have hscale := rContract_final_of_le ha ha₁ hb hc hnorm
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hscale
  exact (congrArg Φ.final.symm hscale).symm.trans (Φ.final.symm_apply_apply _)

private theorem rContract_final_symm_norm_gt {a a₁ b c r : ℝ} (ha : 0 < a) (ha₁ : a < a₁)
    (hb : a₁ < b) (hc : 0 < c) (hr : r ≤ a) {y : E4} (hy : Real.exp (-c) * r < ‖y‖) :
    r < ‖(rContract (c := c) (ha.trans ha₁) hb).final.symm y‖ := by
  let Φ := rContract (c := c) (ha.trans ha₁) hb
  by_contra hle
  push Not at hle
  have hscale : Φ.final (Φ.final.symm y) = Real.exp (-c) • Φ.final.symm y :=
    rContract_final_of_le ha ha₁ hb hc (hle.trans hr)
  rw [Diffeomorph.apply_symm_apply] at hscale
  have hny : ‖y‖ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
    calc ‖y‖ = ‖Real.exp (-c) • Φ.final.symm y‖ := congrArg norm hscale
      _ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound : Real.exp (-c) * ‖Φ.final.symm y‖ ≤ Real.exp (-c) * r :=
    mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  linarith

private theorem rContract_final_symm_norm_ge {a a₁ b c r : ℝ} (ha : 0 < a) (ha₁ : a < a₁)
    (hb : a₁ < b) (hc : 0 < c) (hr : r ≤ a) {y : E4} (hy : Real.exp (-c) * r ≤ ‖y‖) :
    r ≤ ‖(rContract (c := c) (ha.trans ha₁) hb).final.symm y‖ := by
  let Φ := rContract (c := c) (ha.trans ha₁) hb
  by_contra hlt
  push Not at hlt
  have hscale : Φ.final (Φ.final.symm y) = Real.exp (-c) • Φ.final.symm y :=
    rContract_final_of_le ha ha₁ hb hc (hlt.le.trans hr)
  rw [Diffeomorph.apply_symm_apply] at hscale
  have hny : ‖y‖ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
    calc ‖y‖ = ‖Real.exp (-c) • Φ.final.symm y‖ := congrArg norm hscale
      _ = Real.exp (-c) * ‖Φ.final.symm y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hstrict : Real.exp (-c) * ‖Φ.final.symm y‖ < Real.exp (-c) * r :=
    mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
  linarith

private theorem rContract_symm_surface_equiv {H : FramedLink → Type} {ℓ : FramedLink}
    {R r_c r₀ a₁' b' c : ℝ} (hR1 : 1 ≤ R) (hr_c_r₀ : r_c < r₀) (hr₀_pos : 0 < r₀)
    (hr₀_lt : r₀ < 1) (hr₀_a₁' : r₀ < a₁') (ha₁'_b' : a₁' < b') (hc_pos : 0 < c)
    (G : BallFilling H ℓ)
    (hcG : ∀ y, r_c ≤ ‖y‖ → G.surface.f y = ℓ.f y ∧ (y ∈ G.surface.carrier ↔ y ∈ ℓ.cone))
    (z : E4) :
    ((rContract (c := c) (a₁ := R + 1) (b := R + 2) (by linarith) (by linarith)).final.symm z ∈
        G.surface.carrier ↔
      (rContract (c := c) (a₁ := a₁') (b := b') (hr₀_pos.trans hr₀_a₁') ha₁'_b').final.symm z ∈
        G.surface.carrier) ∧
      G.surface.f
        ((rContract (c := c) (a₁ := R + 1) (b := R + 2) (by linarith) (by linarith)).final.symm z) =
      G.surface.f ((rContract (c := c) (a₁ := a₁') (b := b')
        (hr₀_pos.trans hr₀_a₁') ha₁'_b').final.symm z) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let α : Diffeotopy (𝓡 4) ∞ E4 := rContract (c := c) (a₁ := R + 1) (b := R + 2)
    (by linarith) (by linarith)
  let β : Diffeotopy (𝓡 4) ∞ E4 := rContract (c := c) (a₁ := a₁') (b := b')
    (hr₀_pos.trans hr₀_a₁') ha₁'_b'
  by_cases hz : ‖z‖ ≤ Real.exp (-c) * r₀
  · have hαs : α.final.symm z = Real.exp c • z :=
      rContract_final_symm_of_le hR0 (lt_add_one R) (by linarith) hc_pos
        (hz.trans (mul_le_mul_of_nonneg_left (hr₀_lt.le.trans hR1) (Real.exp_pos _).le))
    have hβs : β.final.symm z = Real.exp c • z :=
      rContract_final_symm_of_le hr₀_pos hr₀_a₁' ha₁'_b' hc_pos hz
    rw [hαs, hβs]
    exact ⟨Iff.rfl, rfl⟩
  · push Not at hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((mul_pos (Real.exp_pos _) hr₀_pos).trans hz)
    have hz_rc : Real.exp (-c) * r_c ≤ ‖z‖ :=
      (mul_le_mul_of_nonneg_left hr_c_r₀.le (Real.exp_pos _).le).trans hz.le
    have hα_ge : r_c ≤ ‖α.final.symm z‖ :=
      rContract_final_symm_norm_ge hR0 (lt_add_one R) (by linarith) hc_pos
        ((hr_c_r₀.trans hr₀_lt).le.trans hR1) hz_rc
    have hβ_ge : r_c ≤ ‖β.final.symm z‖ :=
      rContract_final_symm_norm_ge hr₀_pos hr₀_a₁' ha₁'_b' hc_pos hr_c_r₀.le hz_rc
    obtain ⟨μ₁, hμ₁, hμ₁eq⟩ := rContract_final_symm_radial
      (a₁ := R + 1) (b := R + 2) (by linarith) (by linarith) hc_pos hz0
    obtain ⟨μ₂, hμ₂, hμ₂eq⟩ :=
      rContract_final_symm_radial (a₁ := a₁') (b := b') (hr₀_pos.trans hr₀_a₁') ha₁'_b' hc_pos hz0
    have h1 := hcG (α.final.symm z) hα_ge
    have h2 := hcG (β.final.symm z) hβ_ge
    rw [h1.1, h2.1, h1.2, h2.2, hμ₁eq, hμ₂eq,
      ℓ.f_smul μ₁ (zero_lt_one.trans_le hμ₁), ℓ.f_smul μ₂ (zero_lt_one.trans_le hμ₂),
      ℓ.smul_mem_cone μ₁ (zero_lt_one.trans_le hμ₁),
      ℓ.smul_mem_cone μ₂ (zero_lt_one.trans_le hμ₂)]
    exact ⟨Iff.rfl, rfl⟩

/-- **Unit-ball isotopy compression** (MWW Definition 5.3; F l.582–601): any ambient
isotopy between two ball fillings lying in the unit ball can be replaced by a diffeotopy
with compact support strictly inside `ball 0 1`, inducing the same input bijection. -/
theorem BallFilling.exists_isotopicAlong_supported_in_unitBall {H : FramedLink → Type}
    {ℓ : FramedLink} {G₁ G₂ : BallFilling H ℓ} {Φ : Diffeotopy (𝓡 4) ∞ E4}
    {e : Fin G₁.n ≃ Fin G₂.n} (hG₁ : G₁.IsInUnitBall) (hG₂ : G₂.IsInUnitBall)
    (hiso : G₁.IsotopicAlong G₂ Φ e) :
    ∃ (Ψ : Diffeotopy (𝓡 4) ∞ E4) (K : Set E4),
      IsCompact K ∧ K ⊆ ball (0 : E4) 1 ∧ (∀ t, ∀ y ∉ K, Ψ (t, y) = y) ∧
        G₁.IsotopicAlong G₂ Ψ e := by
  obtain ⟨⟨K₀, hK₀, hfix₀⟩, htag, hchart, hcar, hgerm⟩ := hiso
  obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.subset_ball (0 : E4)
  set R : ℝ := max R₀ 1 with hR_def
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hfixR (t : unitInterval) (y : E4) (hy : R ≤ ‖y‖) : Φ (t, y) = y :=
    hfix₀ t y fun hyK =>
      (not_lt_of_ge ((le_max_left R₀ 1).trans hy)) (mem_ball_zero_iff.mp (hR₀ hyK))
  obtain ⟨hballs₁, r₁, hr₁, hcone₁⟩ := hG₁
  obtain ⟨hballs₂, r₂, hr₂, hcone₂⟩ := hG₂
  have hKballs : IsCompact ((⋃ j, G₁.chart j '' closedBall (0 : E4) 1) ∪
      (⋃ j, G₂.chart j '' closedBall (0 : E4) 1)) := by
    refine (isCompact_iUnion fun j => ?_).union (isCompact_iUnion fun j => ?_)
    · exact (isCompact_closedBall 0 1).image_of_continuousOn (G₁.isBallChart j).continuousOn
    · exact (isCompact_closedBall 0 1).image_of_continuousOn (G₂.isBallChart j).continuousOn
  have hKballs_sub : (⋃ j, G₁.chart j '' closedBall (0 : E4) 1) ∪
      (⋃ j, G₂.chart j '' closedBall (0 : E4) 1) ⊆ ball (0 : E4) 1 :=
    union_subset (iUnion_subset hballs₁) (iUnion_subset hballs₂)
  obtain ⟨s, hs, hKs⟩ := exists_lt_subset_ball hKballs.isClosed hKballs_sub
  set r_c : ℝ := max (max r₁ r₂) (max s (1 / 4)) with hr_c_def
  have hr_c_lt : r_c < 1 := max_lt (max_lt hr₁ hr₂) (max_lt hs (by norm_num))
  have hr_c_pos : 0 < r_c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
    ((le_max_right _ _).trans (le_max_right _ _))
  set r₀ : ℝ := (r_c + 1) / 2 with hr₀_def
  have hr_c_r₀ : r_c < r₀ := by linarith
  have hr₀_pos : 0 < r₀ := hr_c_pos.trans hr_c_r₀
  have hr₀_lt : r₀ < 1 := by linarith
  set b' : ℝ := (r₀ + 1) / 2 with hb'_def
  set a₁' : ℝ := (r₀ + b') / 2 with ha₁'_def
  have hr₀_a₁' : r₀ < a₁' := by linarith
  have ha₁'_b' : a₁' < b' := by linarith
  have hb'_lt : b' < 1 := by linarith
  set c : ℝ := Real.log (2 * R / r₀ + 2) with hc_def
  have hc_pos : 0 < c := Real.log_pos (by
    have : 0 < 2 * R / r₀ := div_pos (by linarith) hr₀_pos
    linarith)
  have hexp_R : Real.exp (-c) * R < b' := by
    have hpos : 0 < 2 * R / r₀ + 2 := by
      have : 0 < 2 * R / r₀ := div_pos (by linarith) hr₀_pos
      linarith
    have hexp : Real.exp (-c) = (2 * R / r₀ + 2)⁻¹ := by
      rw [hc_def, Real.exp_neg, Real.exp_log hpos]
    rw [hexp, inv_mul_lt_iff₀ hpos]
    have h1 : R < (2 * R / r₀) * r₀ := by
      rw [div_mul_cancel₀ _ hr₀_pos.ne']
      linarith
    have h2 : (2 * R / r₀) * r₀ ≤ (2 * R / r₀ + 2) * b' := by
      have hr₀b' : r₀ ≤ b' := by linarith
      nlinarith [div_pos (by linarith : 0 < 2 * R) hr₀_pos]
    linarith
  let α : Diffeotopy (𝓡 4) ∞ E4 := rContract (c := c) (a₁ := R + 1) (b := R + 2)
    (by linarith) (by linarith)
  let β : Diffeotopy (𝓡 4) ∞ E4 := rContract (c := c) (a₁ := a₁') (b := b')
    (hr₀_pos.trans hr₀_a₁') ha₁'_b'
  let Φα : Diffeotopy (𝓡 4) ∞ E4 := Φ.transDiffeomorph α.final
  let Ψ : Diffeotopy (𝓡 4) ∞ E4 := (β.trans Φα).trans β.symm
  have hΨ_fix : ∀ t, ∀ y ∉ closedBall (0 : E4) b', Ψ (t, y) = y := by
    intro t y hy
    have hyb' : b' < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h)
    have hβy : β (t, y) = y := rContract_eq_self (hr₀_pos.trans hr₀_a₁') ha₁'_b' t hyb'.le
    have hβsy : β.symm (t, y) = y :=
      (congrArg (fun z => β.symm (t, z)) hβy).symm.trans (β.symm_apply_mk_apply t y)
    have hαR : R < ‖α.final.symm y‖ :=
      rContract_final_symm_norm_gt hR0 (lt_add_one R) (by linarith) hc_pos le_rfl
        (hexp_R.trans hyb')
    have hΦαy : Φα (t, y) = y := by
      simp only [Φα, Diffeotopy.transDiffeomorph_apply, hfixR t _ hαR.le,
        Diffeomorph.apply_symm_apply]
    simp only [Ψ, Diffeotopy.trans_apply, hβy, hΦαy, hβsy]
  have hmap_equiv : ∀ (G : BallFilling H ℓ)
      (hcG : ∀ y, r_c ≤ ‖y‖ → G.surface.f y = ℓ.f y ∧ (y ∈ G.surface.carrier ↔ y ∈ ℓ.cone)),
      (∀ z : E4, (α.final.symm z ∈ G.surface.carrier ↔ β.final.symm z ∈ G.surface.carrier) ∧
        G.surface.f (α.final.symm z) = G.surface.f (β.final.symm z)) := fun G hcG z =>
    rContract_symm_surface_equiv hR1 hr_c_r₀ hr₀_pos hr₀_lt hr₀_a₁' ha₁'_b' hc_pos G hcG z
  have hG₁_cone : ∀ y, r_c ≤ ‖y‖ → G₁.surface.f y = ℓ.f y ∧ (y ∈ G₁.surface.carrier ↔ y ∈ ℓ.cone) :=
    fun y hy => hcone₁ y (((le_max_left r₁ r₂).trans (le_max_left _ _)).trans hy)
  have hG₂_cone : ∀ y, r_c ≤ ‖y‖ → G₂.surface.f y = ℓ.f y ∧ (y ∈ G₂.surface.carrier ↔ y ∈ ℓ.cone) :=
    fun y hy => hcone₂ y (((le_max_right r₁ r₂).trans (le_max_left _ _)).trans hy)
  have hmap₁ := hmap_equiv G₁ hG₁_cone
  have hmap₂ := hmap_equiv G₂ hG₂_cone
  have hΨ_final (x : E4) :
      Ψ.final x = β.final.symm (α.final (Φ.final (α.final.symm (β.final x)))) := by
    simp only [Ψ, Φα, Diffeotopy.final_trans, Diffeotopy.final_symm, Diffeomorph.coe_trans,
      Function.comp_apply, Diffeotopy.final_apply, Diffeotopy.transDiffeomorph_apply]
  refine ⟨Ψ, closedBall 0 b', isCompact_closedBall 0 b', closedBall_subset_ball hb'_lt, hΨ_fix,
    ⟨closedBall 0 b', isCompact_closedBall 0 b', hΨ_fix⟩, htag, fun i => ?_, ?_, ?_⟩
  · have hnear₁ : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), ‖G₁.chart i y‖ < r₀ := by
      obtain ⟨U, hUo, hBU, _, hloc⟩ := G₁.isBallChart i
      have hcont : ContinuousOn (G₁.chart i) U := fun y hy =>
        (hloc y hy).1.contMDiffAt.continuousAt.continuousWithinAt
      have hopen : IsOpen (U ∩ G₁.chart i ⁻¹' ball (0 : E4) r₀) :=
        hcont.isOpen_inter_preimage hUo isOpen_ball
      have hsub : closedBall (0 : E4) 1 ⊆ U ∩ G₁.chart i ⁻¹' ball (0 : E4) r₀ := fun y hy => by
        refine ⟨hBU hy, mem_ball_zero_iff.mpr ?_⟩
        have hs' : ‖G₁.chart i y‖ < s := mem_ball_zero_iff.mp
          (hKs (.inl (mem_iUnion.mpr ⟨i, y, hy, rfl⟩)))
        have hsle : s ≤ r_c := (le_max_left s (1 / 4)).trans (le_max_right _ _)
        linarith
      exact eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy => mem_ball_zero_iff.mp hy.2
    have hnear₂ : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), ‖G₂.chart (e i) y‖ < r₀ := by
      obtain ⟨U, hUo, hBU, _, hloc⟩ := G₂.isBallChart (e i)
      have hcont : ContinuousOn (G₂.chart (e i)) U := fun y hy =>
        (hloc y hy).1.contMDiffAt.continuousAt.continuousWithinAt
      have hopen : IsOpen (U ∩ G₂.chart (e i) ⁻¹' ball (0 : E4) r₀) :=
        hcont.isOpen_inter_preimage hUo isOpen_ball
      have hsub : closedBall (0 : E4) 1 ⊆ U ∩ G₂.chart (e i) ⁻¹' ball (0 : E4) r₀ := fun y hy => by
        refine ⟨hBU hy, mem_ball_zero_iff.mpr ?_⟩
        have hs' : ‖G₂.chart (e i) y‖ < s := mem_ball_zero_iff.mp
          (hKs (.inr (mem_iUnion.mpr ⟨e i, y, hy, rfl⟩)))
        have hsle : s ≤ r_c := (le_max_left s (1 / 4)).trans (le_max_right _ _)
        linarith
      exact eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy => mem_ball_zero_iff.mp hy.2
    filter_upwards [hchart i, hnear₁, hnear₂] with y hch hy₁ hy₂
    rw [hΨ_final]
    have hβ₁ : β.final (G₁.chart i y) = Real.exp (-c) • G₁.chart i y :=
      rContract_final_of_le hr₀_pos hr₀_a₁' ha₁'_b' hc_pos hy₁.le
    have hα₁ : α.final (G₁.chart i y) = Real.exp (-c) • G₁.chart i y :=
      rContract_final_of_le hR0 (lt_add_one R) (by linarith) hc_pos
        (hy₁.le.trans (hr₀_lt.le.trans hR1))
    have hαs₁ : α.final.symm (β.final (G₁.chart i y)) = G₁.chart i y := by
      rw [hβ₁, ← hα₁, Diffeomorph.symm_apply_apply]
    have hα₂ : α.final (G₂.chart (e i) y) = Real.exp (-c) • G₂.chart (e i) y :=
      rContract_final_of_le hR0 (lt_add_one R) (by linarith) hc_pos
        (hy₂.le.trans (hr₀_lt.le.trans hR1))
    have hβ₂ : β.final (G₂.chart (e i) y) = Real.exp (-c) • G₂.chart (e i) y :=
      rContract_final_of_le hr₀_pos hr₀_a₁' ha₁'_b' hc_pos hy₂.le
    rw [hαs₁, ← hch, hα₂, ← hβ₂, Diffeomorph.symm_apply_apply]
  · ext y
    have hcar_iff : y ∈ Ψ.final '' G₁.surface.carrier ↔ Ψ.final.symm y ∈ G₁.surface.carrier :=
      ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, Diffeomorph.symm_apply_apply]; exact hx,
       fun hy => ⟨Ψ.final.symm y, hy, Diffeomorph.apply_symm_apply _ _⟩⟩
    have hΨs :
        Ψ.final.symm y = β.final.symm (α.final (Φ.final.symm (α.final.symm (β.final y)))) := by
      apply Ψ.final.injective
      change Ψ.final (Ψ.final.symm y) =
        Ψ.final (β.final.symm (α.final (Φ.final.symm (α.final.symm (β.final y)))))
      rw [Diffeomorph.apply_symm_apply, hΨ_final]
      simp only [Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply]
    rw [hcar_iff, hΨs, ← (hmap₁ _).1, Diffeomorph.symm_apply_apply]
    have hΦ_iff : Φ.final.symm (α.final.symm (β.final y)) ∈ G₁.surface.carrier ↔
        α.final.symm (β.final y) ∈ G₂.surface.carrier := by
      rw [hcar]
      exact ⟨fun h => ⟨_, h, Diffeomorph.apply_symm_apply _ _⟩,
        fun ⟨x, hx, hxy⟩ => by rw [← hxy, Diffeomorph.symm_apply_apply]; exact hx⟩
    rw [hΦ_iff, (hmap₂ _).1, Diffeomorph.symm_apply_apply]
  · have hopen_pull : ∀ᶠ w in 𝓝ˢ (α.final.symm '' (β.final '' G₁.surface.carrier)),
        G₂.surface.f (Φ.final w) = G₁.surface.f w := by
      have hset : α.final.symm '' (β.final '' G₁.surface.carrier) = G₁.surface.carrier := by
        ext x
        constructor
        · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
          exact (hmap₁ (β.final w)).1.mpr (by simpa only [Diffeomorph.symm_apply_apply] using hw)
        · intro hx
          refine ⟨α.final x, ⟨β.final.symm (α.final x), ?_, Diffeomorph.apply_symm_apply _ _⟩,
            Diffeomorph.symm_apply_apply _ _⟩
          exact (hmap₁ (α.final x)).1.mp (by simpa only [Diffeomorph.symm_apply_apply] using hx)
      rw [hset]
      exact hgerm
    have hcont_ab : Continuous (fun x : E4 => α.final.symm (β.final x)) :=
      α.final.symm.continuous.comp β.final.continuous
    have hpull : ∀ᶠ x in 𝓝ˢ G₁.surface.carrier,
        G₂.surface.f (Φ.final (α.final.symm (β.final x))) =
          G₁.surface.f (α.final.symm (β.final x)) := by
      rw [eventually_nhdsSet_iff_forall] at hopen_pull ⊢
      intro x hx
      have hx' : α.final.symm (β.final x) ∈ α.final.symm '' (β.final '' G₁.surface.carrier) :=
        ⟨β.final x, ⟨x, hx, rfl⟩, rfl⟩
      exact hcont_ab.continuousAt.eventually (hopen_pull _ hx')
    filter_upwards [hpull] with x hx
    rw [hΨ_final]
    have h2 := (hmap₂ (α.final (Φ.final (α.final.symm (β.final x))))).2
    rw [Diffeomorph.symm_apply_apply] at h2
    have h1 := (hmap₁ (β.final x)).2
    rw [Diffeomorph.symm_apply_apply] at h1
    exact h2.symm.trans (hx.trans h1)

/-- Push a diffeotopy `Ψ` compactly supported inside `ball 0 1` forward along an open ball
chart `F.chart i` to a diffeotopy `Θ` of `E4` supported on `F.chart i '' K`. -/
private theorem exists_chart_pushforward_diffeotopy {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (i : Fin F.n) (Ψ : Diffeotopy (𝓡 4) ∞ E4)
    (K : Set E4) (hK : IsCompact K) (hKball : K ⊆ ball (0 : E4) 1)
    (hfixΨ : ∀ t, ∀ y ∉ K, Ψ (t, y) = y) :
    ∃ Θ : Diffeotopy (𝓡 4) ∞ E4,
      IsCompact (F.chart i '' K) ∧
      (∀ t, ∀ y ∉ F.chart i '' K, Θ (t, y) = y) ∧
      (∀ t y, Ψ (t, y) ∈ ball (0 : E4) 1 ↔ y ∈ ball (0 : E4) 1) ∧
      (∀ y ∈ ball (0 : E4) 1, Θ.final (F.chart i y) = F.chart i (Ψ.final y)) ∧
      (∀ y ∈ closedBall (0 : E4) 1,
        ∀ᶠ w in 𝓝 y, Θ.final (F.chart i w) = F.chart i (Ψ.final w)) ∧
      (∀ y ∈ closedBall (0 : E4) 1, Filter.map (F.chart i) (𝓝 y) = 𝓝 (F.chart i y)) := by
  let B : TopologicalSpace.Opens E4 := ⟨ball (0 : E4) 1, isOpen_ball⟩
  have hB_inv (t : unitInterval) (y : E4) : Ψ (t, y) ∈ (B : Set E4) ↔ y ∈ (B : Set E4) := by
    by_cases hyK : y ∈ K
    · refine ⟨fun _ => hKball hyK, fun _ => ?_⟩
      by_contra hnot
      have hfix' : (Ψ.timeSlice t) (Ψ (t, y)) = (Ψ.timeSlice t) y := by
        rw [Diffeotopy.timeSlice_apply, Diffeotopy.timeSlice_apply]
        exact hfixΨ t (Ψ (t, y)) fun hm => hnot (hKball hm)
      have h1 : Ψ (t, y) = y := (Ψ.timeSlice t).injective hfix'
      exact hnot (h1.symm ▸ hKball hyK)
    · rw [hfixΨ t y hyK]
  have hB_inv_symm (t : unitInterval) (y : E4) :
      Ψ.symm (t, y) ∈ (B : Set E4) ↔ y ∈ (B : Set E4) := by
    have h1 := hB_inv t (Ψ.symm (t, y))
    rw [Ψ.apply_mk_symm_apply] at h1
    exact h1.symm
  let Λ_equiv : (unitInterval × B) ≃ (unitInterval × B) :=
    { toFun := fun p => (p.1, ⟨Ψ (p.1, p.2.val), (hB_inv p.1 p.2.val).mpr p.2.property⟩)
      invFun := fun p => (p.1, ⟨Ψ.symm (p.1, p.2.val), (hB_inv_symm p.1 p.2.val).mpr p.2.property⟩)
      left_inv := fun ⟨t, ⟨y, hy⟩⟩ => Prod.ext rfl (Subtype.ext (Ψ.symm_apply_mk_apply t y))
      right_inv := fun ⟨t, ⟨y, hy⟩⟩ => Prod.ext rfl (Subtype.ext (Ψ.apply_mk_symm_apply t y)) }
  let Λ : Diffeotopy (𝓡 4) ∞ B :=
    { toDiffeomorph :=
        { toEquiv := Λ_equiv
          contMDiff_toFun :=
            contMDiff_fst.prodMk ((ContMDiff.subtypeVal_comp_iff B _).mp
              (Ψ.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd))))
          contMDiff_invFun :=
            contMDiff_fst.prodMk ((ContMDiff.subtypeVal_comp_iff B _).mp
              (Ψ.symm.contMDiff.comp (contMDiff_fst.prodMk
                (contMDiff_subtypeVal.comp contMDiff_snd)))) }
      fst_apply := fun _ => rfl
      snd_apply_zero' := fun y => Subtype.ext (Ψ.apply_zero y.val) }
  obtain ⟨U, hUo, hBU, hinj, hloc⟩ := F.isBallChart i
  have hB_sub_U : (B : Set E4) ⊆ U := ball_subset_closedBall.trans hBU
  let χ : B → E4 := fun y => F.chart i y.val
  have hχ_local : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ χ := fun y =>
    (isLocalDiffeomorph_subtype_val (I := 𝓡 4) (n := ∞) (U := B) y).comp
      (hg := (hloc y.val (hB_sub_U y.property)).1)
  have hχ_openEmb : IsOpenEmbedding χ :=
    hχ_local.isLocalHomeomorph.isOpenEmbedding_of_injective fun y z hyz =>
      Subtype.ext (hinj (hB_sub_U y.property) (hB_sub_U z.property) hyz)
  let K' : Set B := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have himg : K' = range (fun x : K => (⟨x.val, hKball x.property⟩ : B)) := by
      ext ⟨y, hyB⟩
      refine ⟨fun hyK => ⟨⟨y, hyK⟩, rfl⟩, fun ⟨⟨w, hwK⟩, hwy⟩ => ?_⟩
      change y ∈ K
      have hwy' : w = y := congrArg Subtype.val hwy
      exact hwy' ▸ hwK
    rw [himg]
    exact isCompact_range (continuous_subtypeVal.subtype_mk _)
  have hΛ_fix : ∀ t, ∀ z ∉ K', Λ (t, z) = z := fun t z hz => Subtype.ext (hfixΨ t z.val hz)
  obtain ⟨Θ, hΘχ, hΘK⟩ := Diffeotopy.exists_extend_of_isCompact hχ_local hχ_openEmb Λ hK' hΛ_fix
  have hχK : χ '' K' = F.chart i '' K := by
    ext x
    exact ⟨fun ⟨⟨y, _⟩, hyK, h⟩ => ⟨y, hyK, h⟩, fun ⟨y, hyK, h⟩ => ⟨⟨y, hKball hyK⟩, hyK, h⟩⟩
  rw [hχK] at hΘK
  have hK_img_compact : IsCompact (F.chart i '' K) :=
    hK.image_of_continuousOn
      ((F.isBallChart i).continuousOn.mono (hKball.trans ball_subset_closedBall))
  have hΘ_on_ball (y : E4) (hy : y ∈ ball (0 : E4) 1) :
      Θ.final (F.chart i y) = F.chart i (Ψ.final y) := by
    rw [Diffeotopy.final_apply, Diffeotopy.final_apply]
    exact hΘχ 1 ⟨y, hy⟩
  refine ⟨Θ, hK_img_compact, hΘK, hB_inv, hΘ_on_ball, fun y hycb => ?_, fun y hycb => ?_⟩
  · by_cases hyB : y ∈ ball (0 : E4) 1
    · exact eventually_of_mem (isOpen_ball.mem_nhds hyB) fun w hw => hΘ_on_ball w hw
    · have hyK : y ∉ K := fun hm => hyB (hKball hm)
      have hyU : y ∈ U := hBU hycb
      have hchK : F.chart i y ∉ F.chart i '' K := fun ⟨w, hwK, hw⟩ =>
        hyK (hinj (hBU (ball_subset_closedBall (hKball hwK))) hyU hw ▸ hwK)
      have hcont_c : ContinuousAt (F.chart i) y := (hloc y hyU).1.contMDiffAt.continuousAt
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK,
        hcont_c.eventually (hK_img_compact.isClosed.isOpen_compl.mem_nhds hchK)]
        with w hwK hchwK
      rw [Θ.final_apply, hΘK 1 _ hchwK, Ψ.final_apply, hfixΨ 1 w hwK]
  · have hlocOn : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (F.chart i) U := fun w => (hloc w w.property).1
    let Φc := hlocOn.partialDiffeomorphOfInjOn hUo hinj
    have hyU : y ∈ U := hBU hycb
    have hsrc : y ∈ Φc.toOpenPartialHomeomorph.source := by
      rw [PartialDiffeomorph.toOpenPartialHomeomorph_source,
        IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
      exact hyU
    have heq_on : F.chart i =ᶠ[𝓝 y] Φc.toOpenPartialHomeomorph :=
      eventually_of_mem (hUo.mem_nhds hyU) fun w _ =>
        (congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn hlocOn hUo hinj) w).symm
    rw [Filter.map_congr heq_on, Φc.toOpenPartialHomeomorph.map_nhds_eq hsrc]
    exact congrArg 𝓝 (congrFun
      (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn hlocOn hUo hinj) y)

/-- **Substitution congruence under ambient isotopy** (MWW Definition 5.3; F l.1294–1302):
substituting ambiently isotopic unit-ball fillings into ambiently isotopic outer fillings
produces ambiently isotopic fillings. -/
theorem Filling.IsSubst.isotopic_congr {ℓ : FramedLink}
    {F₁ F₂ : BallFilling (fun _ => Unit) ℓ} {Φ : Diffeotopy (𝓡 4) ∞ E4}
    {eF : Fin F₁.n ≃ Fin F₂.n} (hF : F₁.IsotopicAlong F₂ Φ eF)
    (i : Fin F₁.n) {G₁ : BallFilling (fun _ => Unit) (F₁.link i)}
    {G₂ : BallFilling (fun _ => Unit) (F₂.link (eF i))}
    (hG₁ : G₁.IsInUnitBall) (hG₂ : G₂.IsInUnitBall)
    (hlink : F₂.link (eF i) = F₁.link i)
    (hG : G₁.Isotopic (hlink ▸ G₂))
    {H₁ H₂ : BallFilling (fun _ => Unit) ℓ}
    (hs₁ : F₁.IsSubst i G₁ H₁) (hs₂ : F₂.IsSubst (eF i) G₂ H₂) :
    H₁.Isotopic H₂ := by
  let G₂' : BallFilling (fun _ => Unit) (F₁.link i) := hlink ▸ G₂
  have hG₂' : G₂'.IsInUnitBall := by
    have : ∀ (ℓ' : FramedLink) (heq : ℓ' = F₁.link i) (G : BallFilling (fun _ => Unit) ℓ'),
        G.IsInUnitBall → (heq ▸ G : BallFilling (fun _ => Unit) (F₁.link i)).IsInUnitBall := by
      rintro _ rfl G h; exact h
    exact this _ hlink G₂ hG₂
  obtain ⟨Ψ₀, eG, hΨ₀⟩ := hG
  obtain ⟨Ψ, K, hK, hKball, hfixΨ, hΨ⟩ :=
    BallFilling.exists_isotopicAlong_supported_in_unitBall hG₁ hG₂' hΨ₀
  obtain ⟨Θ, hK_img_compact, hΘK, hB_inv, hΘ_on_ball, hΘ_near_cb, hmap_nhds⟩ :=
    exists_chart_pushforward_diffeotopy F₁ i Ψ K hK hKball hfixΨ
  obtain ⟨e₁, h₁_out, h₁_in, h₁_car, h₁_fout, h₁_fin⟩ := hs₁
  obtain ⟨e₂, h₂_out, h₂_in, h₂_car, h₂_fout, h₂_fin⟩ := hs₂
  have hG₂_eq : G₂'.n = G₂.n ∧ G₂'.surface = G₂.surface := by
    have : ∀ (ℓ' : FramedLink) (heq : ℓ' = F₁.link i) (G : BallFilling (fun _ => Unit) ℓ'),
        (heq ▸ G : BallFilling (fun _ => Unit) (F₁.link i)).n = G.n ∧
        (heq ▸ G : BallFilling (fun _ => Unit) (F₁.link i)).surface = G.surface := by
      rintro _ rfl G; exact ⟨rfl, rfl⟩
    exact this _ hlink G₂
  have hG₂_chart : ∀ (j : Fin G₂'.n), G₂'.chart j = G₂.chart (finCongr hG₂_eq.1 j) := by
    have : ∀ (ℓ' : FramedLink) (heq : ℓ' = F₁.link i) (G : BallFilling (fun _ => Unit) ℓ')
        (h : (heq ▸ G : BallFilling (fun _ => Unit) (F₁.link i)).n = G.n) (j),
        (heq ▸ G : BallFilling (fun _ => Unit) (F₁.link i)).chart j = G.chart (finCongr h j) := by
      rintro _ rfl G _ j; rfl
    exact this _ hlink G₂ hG₂_eq.1
  have hG₂_link : ∀ (j : Fin G₂'.n), G₂'.link j = G₂.link (finCongr hG₂_eq.1 j) := by
    have : ∀ (ℓ' : FramedLink) (heq : ℓ' = F₁.link i) (G : BallFilling (fun _ => Unit) ℓ')
        (h : (heq ▸ G : BallFilling (fun _ => Unit) (F₁.link i)).n = G.n) (j),
        (heq ▸ G : BallFilling (fun _ => Unit) (F₁.link i)).link j = G.link (finCongr h j) := by
      rintro _ rfl G _ j; rfl
    exact this _ hlink G₂ hG₂_eq.1
  let eOut : {j : Fin F₁.n // j ≠ i} ≃ {j : Fin F₂.n // j ≠ eF i} :=
    eF.subtypeEquiv fun j => eF.injective.ne_iff.symm
  let eIn : Fin G₁.n ≃ Fin G₂.n := eG.trans (finCongr hG₂_eq.1)
  let eH : Fin H₁.n ≃ Fin H₂.n := (e₁.trans (eOut.sumCongr eIn)).trans e₂.symm
  obtain ⟨K_Φ, hK_Φ, hfix_Φ⟩ := hF.1
  have hΘ_fix_off : ∀ᶠ x in 𝓝ˢ F₁.surface.carrier, Θ.final x = x := by
    have hsub : F₁.surface.carrier ⊆ (F₁.chart i '' K)ᶜ := fun x hx hxK => by
      obtain ⟨y, hyK, rfl⟩ := hxK
      exact disjoint_left.mp F₁.isFramedSurface.disjoint hx
        (mem_iUnion.mpr ⟨i, y, hKball hyK, rfl⟩)
    exact eventually_of_mem (hK_img_compact.isClosed.isOpen_compl.mem_nhdsSet.mpr hsub)
      fun x hx => (Θ.final_apply x).trans (hΘK 1 x hx)
  refine ⟨Θ.trans Φ, eH, ⟨F₁.chart i '' K ∪ K_Φ, hK_img_compact.union hK_Φ, fun t x hx => ?_⟩,
    fun j => ?_, fun j => ?_, ?_, ?_⟩
  · rw [mem_union, not_or] at hx
    simp only [Diffeotopy.trans_apply, hΘK t x hx.1, hfix_Φ t x hx.2]
  · rcases h : e₁ j with a | b
    · have hj : j = e₁.symm (.inl a) := by rw [← h, Equiv.symm_apply_apply]
      have hej : eH j = e₂.symm (.inl (eOut a)) := by simp [eH, h]
      rw [hej, hj]
      exact (h₂_out (eOut a)).1.trans ((hF.2.1 a.val).trans (h₁_out a).1.symm)
    · have hj : j = e₁.symm (.inr b) := by rw [← h, Equiv.symm_apply_apply]
      have hej : eH j = e₂.symm (.inr (eIn b)) := by simp [eH, h]
      rw [hej, hj]
      have hGtag : G₂'.link (eG b) = G₁.link b := congrArg Sigma.fst (hΨ.2.1 b)
      rw [hG₂_link (eG b)] at hGtag
      have hsig : G₂.tag (eIn b) = G₁.tag b := Sigma.ext hGtag (heq_of_eq rfl)
      exact (h₂_in (eIn b)).1.trans (hsig.trans (h₁_in b).1.symm)
  · rcases h : e₁ j with a | b
    · have hj : j = e₁.symm (.inl a) := by rw [← h, Equiv.symm_apply_apply]
      have hej : eH j = e₂.symm (.inl (eOut a)) := by simp [eH, h]
      rw [hej, hj]
      have hdisj : Disjoint (F₁.chart a.val '' closedBall (0 : E4) 1) (F₁.chart i '' K) :=
        (F₁.disjoint a.property).mono_right (image_mono (hKball.trans ball_subset_closedBall))
      have hfix_a : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
          Θ.final (F₁.chart a.val y) = F₁.chart a.val y := by
        obtain ⟨Va, hVao, hBVa, _, hloca⟩ := F₁.isBallChart a.val
        have hcont : ContinuousOn (F₁.chart a.val) Va := fun y hy =>
          (hloca y hy).1.contMDiffAt.continuousAt.continuousWithinAt
        have hopen : IsOpen (Va ∩ F₁.chart a.val ⁻¹' (F₁.chart i '' K)ᶜ) :=
          hcont.isOpen_inter_preimage hVao hK_img_compact.isClosed.isOpen_compl
        have hsub : closedBall (0 : E4) 1 ⊆ Va ∩ F₁.chart a.val ⁻¹' (F₁.chart i '' K)ᶜ :=
          fun y hy => ⟨hBVa hy, fun hm => disjoint_left.mp hdisj ⟨y, hy, rfl⟩ hm⟩
        exact eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy =>
          (Θ.final_apply _).trans (hΘK 1 _ hy.2)
      filter_upwards [(h₁_out a).2, (h₂_out (eOut a)).2, hF.2.2.1 a.val, hfix_a]
        with y hy₁ hy₂ hFch hΘa
      rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply, hy₁, hΘa]
      exact hy₂.trans hFch
    · have hj : j = e₁.symm (.inr b) := by rw [← h, Equiv.symm_apply_apply]
      have hej : eH j = e₂.symm (.inr (eIn b)) := by simp [eH, h]
      rw [hej, hj]
      have hnearB : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), G₁.chart b y ∈ ball (0 : E4) 1 := by
        obtain ⟨Vb, hVbo, hBVb, _, hlocb⟩ := G₁.isBallChart b
        have hcont : ContinuousOn (G₁.chart b) Vb := fun y hy =>
          (hlocb y hy).1.contMDiffAt.continuousAt.continuousWithinAt
        have hopen : IsOpen (Vb ∩ G₁.chart b ⁻¹' ball (0 : E4) 1) :=
          hcont.isOpen_inter_preimage hVbo isOpen_ball
        exact eventually_of_mem
          (hopen.mem_nhdsSet.mpr fun y hy => ⟨hBVb hy, hG₁.1 b ⟨y, hy, rfl⟩⟩) fun y hy => hy.2
      have hnear_ch : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
          F₂.chart (eF i) (Ψ.final (G₁.chart b y)) =
            Φ.final (F₁.chart i (Ψ.final (G₁.chart b y))) := by
        obtain ⟨Vb, hVbo, hBVb, _, hlocb⟩ := G₁.isBallChart b
        have hcont : ContinuousOn (fun y => Ψ.final (G₁.chart b y)) Vb :=
          Ψ.final.continuous.comp_continuousOn fun y hy =>
            (hlocb y hy).1.contMDiffAt.continuousAt.continuousWithinAt
        obtain ⟨W, hWo, hBW, hWeq⟩ := eventually_nhdsSet_iff_exists.mp (hF.2.2.1 i)
        have hopen : IsOpen (Vb ∩ (fun y => Ψ.final (G₁.chart b y)) ⁻¹' W) :=
          hcont.isOpen_inter_preimage hVbo hWo
        have hsub : closedBall (0 : E4) 1 ⊆ Vb ∩ (fun y => Ψ.final (G₁.chart b y)) ⁻¹' W :=
          fun y hy => ⟨hBVb hy, hBW (by
            dsimp only
            rw [Ψ.final_apply]
            exact ball_subset_closedBall ((hB_inv 1 (G₁.chart b y)).mpr (hG₁.1 b ⟨y, hy, rfl⟩)))⟩
        exact eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy => hWeq _ hy.2
      filter_upwards [(h₁_in b).2, (h₂_in (eIn b)).2, hΨ.2.2.1 b, hnearB, hnear_ch]
        with y hy₁ hy₂ hΨch hyB hFch
      rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply, hy₁,
        hΘ_on_ball _ hyB, ← hFch, ← hΨch, hG₂_chart (eG b)]
      exact hy₂
  · rw [h₁_car, h₂_car, Diffeotopy.final_trans, Diffeomorph.coe_trans, image_comp,
      image_union, image_union]
    have hΘ_surf : Θ.final '' F₁.surface.carrier = F₁.surface.carrier :=
      (image_congr (g := id) fun x hx => hΘ_fix_off.self_of_nhdsSet x hx).trans (image_id _)
    have hΘ_in : Θ.final '' (F₁.chart i '' (G₁.surface.carrier ∩ closedBall (0 : E4) 1)) =
        F₁.chart i '' (G₂.surface.carrier ∩ closedBall (0 : E4) 1) := by
      have hG₂car : G₂.surface.carrier = Ψ.final '' G₁.surface.carrier := by
        rw [← hG₂_eq.2]; exact hΨ.2.2.2.1
      have hΨ_cb (y : E4) : Ψ.final y ∈ closedBall (0 : E4) 1 ↔ y ∈ closedBall (0 : E4) 1 := by
        by_cases hyK : y ∈ K
        · have h1 : Ψ.final y ∈ closedBall (0 : E4) 1 := by
            rw [Ψ.final_apply]
            exact ball_subset_closedBall ((hB_inv 1 y).mpr (hKball hyK))
          exact iff_of_true h1 (ball_subset_closedBall (hKball hyK))
        · have h1 : Ψ.final y = y := (Ψ.final_apply y).trans (hfixΨ 1 y hyK)
          rw [h1]
      have hΘ_cb (y : E4) (hy : y ∈ closedBall (0 : E4) 1) :
          Θ.final (F₁.chart i y) = F₁.chart i (Ψ.final y) := (hΘ_near_cb y hy).self_of_nhds
      ext x
      constructor
      · rintro ⟨_, ⟨y, ⟨hyG, hycb⟩, rfl⟩, rfl⟩
        rw [hΘ_cb y hycb]
        exact ⟨Ψ.final y, ⟨hG₂car ▸ ⟨y, hyG, rfl⟩, (hΨ_cb y).mpr hycb⟩, rfl⟩
      · rintro ⟨z, ⟨hzG, hzcb⟩, rfl⟩
        rw [hG₂car] at hzG
        obtain ⟨y, hyG, rfl⟩ := hzG
        exact ⟨F₁.chart i y, ⟨y, ⟨hyG, (hΨ_cb y).mp hzcb⟩, rfl⟩, hΘ_cb y ((hΨ_cb y).mp hzcb)⟩
    have hΦ_in : Φ.final '' (F₁.chart i '' (G₂.surface.carrier ∩ closedBall (0 : E4) 1)) =
        F₂.chart (eF i) '' (G₂.surface.carrier ∩ closedBall (0 : E4) 1) := by
      rw [image_image]
      exact image_congr fun y hy => ((hF.2.2.1 i).self_of_nhdsSet y hy.2).symm
    rw [hΘ_surf, hF.2.2.2.1, hΘ_in, hΦ_in]
  · rw [h₁_car, nhdsSet_union, eventually_sup]
    constructor
    · have hpull : ∀ᶠ x in 𝓝ˢ F₁.surface.carrier,
          H₂.surface.f (Φ.final x) = F₂.surface.f (Φ.final x) := by
        have h := eventually_nhdsSet_image_symm Φ.final.toHomeomorph.symm (hF.2.2.2.1 ▸ h₂_fout)
        have himg : Φ.final.toHomeomorph.symm '' (Φ.final '' F₁.surface.carrier) =
            F₁.surface.carrier := by
          rw [image_image]
          simp only [Diffeomorph.coe_toHomeomorph_symm, Diffeomorph.symm_apply_apply, image_id']
        rw [himg] at h
        exact h.mono fun x hx => by
          simpa only [Homeomorph.symm_symm, Diffeomorph.coe_toHomeomorph] using hx
      filter_upwards [hΘ_fix_off, hpull, hF.2.2.2.2, h₁_fout] with x hΘx hH₂x hFx hH₁x
      rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply, hΘx]
      exact hH₂x.trans (hFx.trans hH₁x.symm)
    · rw [eventually_nhdsSet_iff_forall]
      rintro _ ⟨y, ⟨hyG, hycb⟩, rfl⟩
      rw [← hmap_nhds y hycb, Filter.eventually_map]
      have hΨy_cb : Ψ.final y ∈ closedBall (0 : E4) 1 := by
        by_cases hyK : y ∈ K
        · rw [Ψ.final_apply]; exact ball_subset_closedBall ((hB_inv 1 y).mpr (hKball hyK))
        · rw [Ψ.final_apply, hfixΨ 1 y hyK]; exact hycb
      have hΨy_G₂ : Ψ.final y ∈ G₂.surface.carrier := by
        rw [← hG₂_eq.2, hΨ.2.2.2.1]; exact ⟨y, hyG, rfl⟩
      have hFch_near : ∀ᶠ w in 𝓝 y,
          F₂.chart (eF i) (Ψ.final w) = Φ.final (F₁.chart i (Ψ.final w)) :=
        Ψ.final.continuous.continuousAt.eventually
          (eventually_nhdsSet_iff_forall.mp (hF.2.2.1 i) (Ψ.final y) hΨy_cb)
      have hH₂_near : ∀ᶠ w in 𝓝 y,
          H₂.surface.f (F₂.chart (eF i) (Ψ.final w)) = G₂.surface.f (Ψ.final w) :=
        Ψ.final.continuous.continuousAt.eventually
          (eventually_nhdsSet_iff_forall.mp h₂_fin (Ψ.final y) ⟨hΨy_G₂, hΨy_cb⟩)
      have hG₂_near : ∀ᶠ w in 𝓝 y, G₂.surface.f (Ψ.final w) = G₁.surface.f w := by
        simpa only [hG₂_eq.2] using eventually_nhdsSet_iff_forall.mp hΨ.2.2.2.2 y hyG
      filter_upwards [hΘ_near_cb y hycb, hFch_near, hH₂_near, hG₂_near,
        eventually_nhdsSet_iff_forall.mp h₁_fin y ⟨hyG, hycb⟩]
        with w hΘw hFchw hH₂w hG₂w hH₁w
      rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply, hΘw, ← hFchw]
      exact hH₂w.trans (hG₂w.trans hH₁w.symm)

/-- **Radial filling isotopy** (MWW Definition 5.1, fifth item; Example 5.4): any radial
ball filling of arbitrary positive radius is ambiently isotopic to the canonical
radius-`1/2` radial spherical cobordism filling. -/
theorem BallFilling.IsRadial.isotopic_radial {ℓ : FramedLink}
    {F : BallFilling (fun _ => Unit) ℓ} (h : F.IsRadial ()) :
    F.Isotopic (SphericalCobordism.radial ℓ).filling := by
  obtain ⟨hn, r, hr, htag, hchart, hcar, hgerm⟩ := h
  have hlink : F.link ⟨0, by omega⟩ = ℓ := congrArg Sigma.fst htag
  let e : Fin F.n ≃ Fin (SphericalCobordism.radial ℓ).filling.n := finCongr hn
  have he0 : ∀ i : Fin F.n, i = ⟨0, by omega⟩ := fun i => Fin.ext (by have := i.isLt; omega)
  have htag_eq : ∀ i : Fin F.n, (SphericalCobordism.radial ℓ).filling.tag (e i) = F.tag i := by
    intro i
    rw [he0 i]
    exact Sigma.ext hlink.symm (heq_of_eq rfl)
  -- Helper: scaling a radial filling of radius `r₂` to `r₁` via `rContract` when `r₁ < r₂`.
  have hshrink : ∀ (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hlt : r₁ < r₂),
      (Filling.radial (H := fun _ => Unit) ℓ r₂ (hr₁.trans hlt) ()).Isotopic
        (Filling.radial (H := fun _ => Unit) ℓ r₁ hr₁ ()) := by
    intro r₁ r₂ hr₁ hlt
    have hr₂ : 0 < r₂ := hr₁.trans hlt
    let c : ℝ := Real.log (r₂ / r₁)
    have hc : 0 < c := Real.log_pos ((one_lt_div hr₁).mpr hlt)
    have hexp : Real.exp (-c) = r₁ / r₂ := by
      rw [Real.exp_neg, Real.exp_log (div_pos hr₂ hr₁), inv_div]
    let Φ := rContract (c := c) (a₁ := r₂ + 1) (b := r₂ + 2) (by linarith) (by linarith)
    have hΦ0 : Φ.final 0 = 0 := by
      have h := rContract_final_of_le (a := r₂ + 1 / 2) (a₁ := r₂ + 1) (b := r₂ + 2) (c := c)
        (by linarith) (by linarith) (by linarith) hc (by simp; linarith : ‖(0 : E4)‖ ≤ r₂ + 1 / 2)
      simpa only [smul_zero] using h
    refine ⟨Φ, Equiv.refl _,
      ⟨closedBall 0 (r₂ + 2), isCompact_closedBall _ _, fun t y hy =>
        rContract_eq_self (a₁ := r₂ + 1) (b := r₂ + 2) (by linarith) (by linarith) t
          (le_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))⟩,
      fun _ => rfl, fun _ => ?_, ?_, ?_⟩
    · refine eventually_of_mem (isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball
        (show (1 : ℝ) < (r₂ + 1 / 2) / r₂ by rw [lt_div_iff₀ hr₂]; linarith))) fun y hy => ?_
      have hny : ‖r₂ • y‖ ≤ r₂ + 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hr₂.le]
        have h1 : ‖y‖ < (r₂ + 1 / 2) / r₂ := mem_ball_zero_iff.mp hy
        have h2 := mul_lt_mul_of_pos_left h1 hr₂
        rw [mul_div_cancel₀ _ hr₂.ne'] at h2
        exact h2.le
      change r₁ • y = Φ.final (r₂ • y)
      rw [rContract_final_of_le (a := r₂ + 1 / 2) (a₁ := r₂ + 1) (b := r₂ + 2) (c := c)
        (by linarith) (by linarith) (by linarith) hc hny,
        hexp, smul_smul, div_mul_cancel₀ _ hr₂.ne']
    · ext z
      simp only [Filling.radial, mem_inter_iff, mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hzc, hzr₁⟩
        have hz0 : z ≠ 0 := norm_pos_iff.mp (hr₁.trans_le hzr₁)
        obtain ⟨μ, hμ1, hμeq⟩ := rContract_final_symm_radial (a₁ := r₂ + 1) (b := r₂ + 2)
          (c := c) (by linarith) (by linarith) hc hz0
        have hge : r₂ ≤ ‖Φ.final.symm z‖ :=
          rContract_final_symm_norm_ge (a := r₂ + 1 / 2) (a₁ := r₂ + 1) (b := r₂ + 2) (c := c)
            (by linarith) (by linarith) (by linarith) hc (by linarith)
            (by rw [hexp, div_mul_cancel₀ _ hr₂.ne']; exact hzr₁)
        refine ⟨Φ.final.symm z, ⟨?_, hge⟩, Diffeomorph.apply_symm_apply _ _⟩
        rw [hμeq, ℓ.smul_mem_cone μ (zero_lt_one.trans_le hμ1)]
        exact hzc
      · rintro ⟨y, ⟨hyc, hyr₂⟩, rfl⟩
        have hy0 : y ≠ 0 := norm_pos_iff.mp (hr₂.trans_le hyr₂)
        have hΦy0 : Φ.final y ≠ 0 := fun h0 => hy0 (Φ.final.injective (h0.trans hΦ0.symm))
        obtain ⟨μ, hμ1, hμeq⟩ := rContract_final_symm_radial (a₁ := r₂ + 1) (b := r₂ + 2)
          (c := c) (by linarith) (by linarith) hc hΦy0
        have hcone : Φ.final y ∈ ℓ.cone := by
          have h1 : y = μ • Φ.final y := (Φ.final.symm_apply_apply y).symm.trans hμeq
          rw [h1, ℓ.smul_mem_cone μ (zero_lt_one.trans_le hμ1)] at hyc
          exact hyc
        refine ⟨hcone, ?_⟩
        by_contra hlt'
        push Not at hlt'
        have hle' : ‖Φ.final y‖ ≤ Real.exp (-c) * (r₂ + 1 / 2) := by
          rw [hexp, mul_add, div_mul_cancel₀ _ hr₂.ne']
          have : 0 < r₁ / r₂ * (1 / 2) := mul_pos (div_pos hr₁ hr₂) (by norm_num)
          linarith
        have hsym := rContract_final_symm_of_le (a := r₂ + 1 / 2) (a₁ := r₂ + 1) (b := r₂ + 2)
          (c := c) (by linarith) (by linarith) (by linarith) hc hle'
        rw [Diffeomorph.symm_apply_apply] at hsym
        have hnorm : ‖y‖ = Real.exp c * ‖Φ.final y‖ := by
          calc ‖y‖ = ‖Real.exp c • Φ.final y‖ := congrArg norm hsym
            _ = Real.exp c * ‖Φ.final y‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexpc : Real.exp c = r₂ / r₁ := Real.exp_log (div_pos hr₂ hr₁)
        rw [hexpc] at hnorm
        have : (r₂ / r₁) * ‖Φ.final y‖ < (r₂ / r₁) * r₁ :=
          mul_lt_mul_of_pos_left hlt' (div_pos hr₂ hr₁)
        rw [div_mul_cancel₀ _ hr₁.ne'] at this
        linarith
    · refine Eventually.of_forall fun y => ?_
      change ℓ.f (Φ.final y) = ℓ.f y
      by_cases hy0 : y = 0
      · subst hy0; rw [hΦ0]
      · have hΦy0 : Φ.final y ≠ 0 := fun h0 => hy0 (Φ.final.injective (h0.trans hΦ0.symm))
        obtain ⟨μ, hμ1, hμeq⟩ := rContract_final_symm_radial (a₁ := r₂ + 1) (b := r₂ + 2)
          (c := c) (by linarith) (by linarith) hc hΦy0
        have h1 : y = μ • Φ.final y := (Φ.final.symm_apply_apply y).symm.trans hμeq
        exact (ℓ.f_smul μ (zero_lt_one.trans_le hμ1) (Φ.final y)).symm.trans (congrArg ℓ.f h1.symm)
  have hF_rad : F.Isotopic (Filling.radial ℓ r hr ()) := by
    refine ⟨Diffeotopy.refl (𝓡 4) ∞ E4, e,
      ⟨∅, isCompact_empty, fun _ _ _ => Diffeotopy.refl_apply _⟩, htag_eq, fun i => ?_, ?_, ?_⟩
    · rw [he0 i]
      refine hchart.mono fun y hy => ?_
      simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq]
      exact hy.symm
    · simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, image_id]
      exact hcar.symm
    · refine hgerm.mono fun y hy => ?_
      simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq]
      exact hy.symm
  have hrad_half : (Filling.radial ℓ r hr ()).Isotopic (SphericalCobordism.radial ℓ).filling := by
    rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
    · exact (hshrink r (1 / 2) hr hlt).symm
    · exact Filling.Isotopic.refl _
    · exact hshrink (1 / 2) r (by norm_num) hgt
  exact hF_rad.trans hrad_half

end RadialCompression

/-! ### Canonical composition of collared spherical cobordisms -/

namespace Movie.SphericalCobordism

/-- A radial input chart gives an inner collar with the original normal equation
and carrier of the source link (F l.589–598). -/
theorem exists_inner_collar_data {src dst : FramedLink}
    (S : SphericalCobordism src dst) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧
      (∀ {y : E4}, ‖y‖ < 1 + 2 * δ → S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y) ∧
      (∀ {z : E4}, 1 / 2 - δ < ‖z‖ → ‖z‖ < 1 / 2 + δ →
        S.filling.surface.f z = src.f z ∧
          (1 / 2 ≤ ‖z‖ → (z ∈ S.filling.surface.carrier ↔ z ∈ src.cone))) ∧
      (∀ {z : E4}, ‖z‖ < 1 / 2 → z ∉ S.filling.surface.carrier) := by
  obtain ⟨U₁, hU₁o, hU₁s, hU₁e⟩ := eventually_nhdsSet_iff_exists.mp S.input_chart
  obtain ⟨r₁, hr₁, hr₁s⟩ := exists_larger_ball hU₁o hU₁s
  have hcol : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
      S.filling.surface.f (S.filling.chart S.inputIndex y) = src.f y ∧
        (1 ≤ ‖y‖ → (S.filling.chart S.inputIndex y ∈ S.filling.surface.carrier ↔
          y ∈ src.cone)) := by
    simpa only [S.link_eq_source S.inputIndex] using S.filling.collar S.inputIndex
  obtain ⟨U₂, hU₂o, hU₂s, hU₂e⟩ := eventually_nhdsSet_iff_exists.mp hcol
  obtain ⟨ε, hε, hεs⟩ :=
    (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open hU₂o hU₂s
  set δ : ℝ := min (min (ε / 2) ((r₁ - 1) / 2)) (1 / 8 : ℝ)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ_ε : 2 * δ ≤ ε := by
    have := (min_le_left (min (ε / 2) ((r₁ - 1) / 2)) (1 / 8 : ℝ)).trans (min_le_left _ _)
    linarith
  have hδ_r₁ : 1 + 2 * δ ≤ r₁ := by
    have := (min_le_left (min (ε / 2) ((r₁ - 1) / 2)) (1 / 8 : ℝ)).trans (min_le_right _ _)
    linarith
  have hch {y : E4} (hy : ‖y‖ < 1 + 2 * δ) : S.filling.chart S.inputIndex y = (1 / 2 : ℝ) • y :=
    hU₁e y (hr₁s (mem_ball_zero_iff.mpr (hy.trans_le hδ_r₁)))
  have hmem {y : E4} (hlo : 1 - 2 * δ < ‖y‖) (hhi : ‖y‖ < 1 + 2 * δ) : y ∈ U₂ := by
    have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
    have hy0 : 0 < ‖y‖ := by linarith
    refine hεs (mem_thickening_iff.mpr ⟨‖y‖⁻¹ • y, ?_, ?_⟩)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
    · rw [dist_eq_norm]
      have hsub : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, ← abs_of_pos hy0, ← abs_mul, sub_mul, one_mul,
        abs_of_pos hy0, inv_mul_cancel₀ hy0.ne', abs_lt]
      constructor <;> linarith
  refine ⟨δ, hδ, min_le_right _ _, fun hy => hch hy, ?_, ?_⟩
  · intro z hlo hhi
    let y : E4 := (2 : ℝ) • z
    have hny : ‖y‖ = 2 * ‖z‖ := by simp [y, norm_smul]
    have hchz : S.filling.chart S.inputIndex y = z := by
      rw [hch (by linarith), show (1 / 2 : ℝ) • y = z by simp [y, smul_smul]]
    have hU := hU₂e y (hmem (by linarith) (by linarith))
    rw [hchz] at hU
    exact ⟨hU.1.trans (src.f_smul 2 two_pos z),
      fun hge => (hU.2 (by linarith)).trans (src.smul_mem_cone 2 two_pos z)⟩
  · intro z hz hmemz
    have hball : z ∈ S.filling.chart S.inputIndex '' ball (0 : E4) 1 :=
      ⟨(2 : ℝ) • z, by rw [mem_ball_zero_iff, norm_smul]; norm_num; linarith,
        by rw [hch (by rw [norm_smul]; norm_num; linarith), smul_smul]; norm_num⟩
    exact disjoint_left.mp S.filling.isFramedSurface.disjoint hmemz
      (mem_iUnion.mpr ⟨S.inputIndex, hball⟩)

open Classical in
/-- Raw grafted surface obtained by inserting `S₁` (scaled by `1/2`) into the radius-`1/2`
incoming ball of `S₂` (MWW l.1045–1076; F l.1294–1302). -/
def rawCompSurface {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) : SurfaceData E4 where
  carrier := S₂.filling.surface.carrier ∪
    (fun y : E4 => (1 / 2 : ℝ) • y) '' (S₁.filling.surface.carrier ∩ closedBall (0 : E4) 1)
  f z := if ‖z‖ < 1 / 2 then S₁.filling.surface.f ((2 : ℝ) • z) else S₂.filling.surface.f z

open Classical in
private theorem rawCompSurface_seam {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂)
    {δ₂ r₁ η : ℝ} (hη : 0 < η) (hη_r₁ : η ≤ (1 - r₁) / 4) (hη_δ₂ : η ≤ δ₂ / 2)
    (hcone₁ : ∀ y, r₁ ≤ ‖y‖ → S₁.filling.surface.f y = ℓ₁.f y ∧
      (y ∈ S₁.filling.surface.carrier ↔ y ∈ ℓ₁.cone))
    (hcol₂ : ∀ {z : E4}, 1 / 2 - δ₂ < ‖z‖ → ‖z‖ < 1 / 2 + δ₂ →
      S₂.filling.surface.f z = ℓ₁.f z ∧
        (1 / 2 ≤ ‖z‖ → (z ∈ S₂.filling.surface.carrier ↔ z ∈ ℓ₁.cone)))
    (hmiss₂ : ∀ {z : E4}, ‖z‖ < 1 / 2 → z ∉ S₂.filling.surface.carrier)
    (z : E4) (hlo : 1 / 2 - η < ‖z‖) (hhi : ‖z‖ < 1 / 2 + η) :
    (rawCompSurface S₁ S₂).f z = ℓ₁.f z ∧
      (z ∈ (rawCompSurface S₁ S₂).carrier ↔ z ∈ ℓ₁.cone) := by
  have hc₂ := hcol₂ (z := z) (by linarith) (by linarith)
  have h2z_ge : r₁ ≤ ‖(2 : ℝ) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hc₁ := hcone₁ ((2 : ℝ) • z) h2z_ge
  refine ⟨?_, ?_⟩
  · dsimp only [rawCompSurface]
    split_ifs
    · exact hc₁.1.trans (ℓ₁.f_smul 2 two_pos z)
    · exact hc₂.1
  · dsimp only [rawCompSurface]
    by_cases hz : ‖z‖ < 1 / 2
    · constructor
      · rintro (hz₂ | ⟨y, ⟨hy₁, _⟩, rfl⟩)
        · exact (hmiss₂ hz hz₂).elim
        · have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • y) = y := by rw [smul_smul]; norm_num
          have hyr : r₁ ≤ ‖y‖ := by rwa [h2] at h2z_ge
          exact (ℓ₁.smul_mem_cone (1 / 2) (by norm_num) y).mpr ((hcone₁ y hyr).2.mp hy₁)
      · intro hzc
        refine .inr ⟨(2 : ℝ) • z, ⟨?_, ?_⟩, by dsimp only; rw [smul_smul]; norm_num⟩
        · exact hc₁.2.mpr ((ℓ₁.smul_mem_cone 2 two_pos z).mpr hzc)
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
    · push Not at hz
      constructor
      · rintro (hz₂ | ⟨y, ⟨hy₁, _⟩, rfl⟩)
        · exact (hc₂.2 hz).mp hz₂
        · have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • y) = y := by rw [smul_smul]; norm_num
          have hyr : r₁ ≤ ‖y‖ := by rwa [h2] at h2z_ge
          exact (ℓ₁.smul_mem_cone (1 / 2) (by norm_num) y).mpr ((hcone₁ y hyr).2.mp hy₁)
      · intro hzc
        exact .inl ((hc₂.2 hz).mpr hzc)

open Classical in
private theorem isFramedSurface_rawComp {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    IsFramedSurface (rawCompSurface S₁ S₂) (ball (0 : E4) (1 / 4)) := by
  obtain ⟨δ₁, hδ₁, _, _, _, hmiss₁⟩ := exists_inner_collar_data S₁
  obtain ⟨δ₂, hδ₂, _, _, hcol₂, hmiss₂⟩ := exists_inner_collar_data S₂
  obtain ⟨_, r₁, hr₁, hcone₁⟩ := S₁.inUnitBall
  set η : ℝ := min ((1 - r₁) / 4) (δ₂ / 2) with hη_def
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hseam : ∀ z : E4, 1 / 2 - η < ‖z‖ → ‖z‖ < 1 / 2 + η →
      (rawCompSurface S₁ S₂).f z = ℓ₁.f z ∧
        (z ∈ (rawCompSurface S₁ S₂).carrier ↔ z ∈ ℓ₁.cone) :=
    rawCompSurface_seam S₁ S₂ hη (min_le_left _ _) (min_le_right _ _) hcone₁ hcol₂ hmiss₂
  have hclosed : IsClosed (rawCompSurface S₁ S₂).carrier := by
    refine S₂.filling.isFramedSurface.isClosed.union ?_
    have hcomp : IsCompact (S₁.filling.surface.carrier ∩ closedBall (0 : E4) 1) :=
      (isCompact_closedBall 0 1).of_isClosed_subset
        (S₁.filling.isFramedSurface.isClosed.inter isClosed_closedBall) inter_subset_right
    exact (hcomp.image (continuous_const_smul (1 / 2 : ℝ))).isClosed
  have hdisj : Disjoint (rawCompSurface S₁ S₂).carrier (ball (0 : E4) (1 / 4)) := by
    rw [disjoint_left]
    rintro z (hz₂ | ⟨y, ⟨hy₁, -⟩, rfl⟩) hzb
    · have hnz : ‖z‖ < 1 / 4 := mem_ball_zero_iff.mp hzb
      exact hmiss₂ (by linarith) hz₂
    · have hnz : ‖(1 / 2 : ℝ) • y‖ < 1 / 4 := mem_ball_zero_iff.mp hzb
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hnz
      exact hmiss₁ (by linarith) hy₁
  have hf0 : ∀ z ∈ (rawCompSurface S₁ S₂).carrier, (rawCompSurface S₁ S₂).f z = 0 := by
    intro z hz
    rcases lt_trichotomy ‖z‖ (1 / 2) with hlt | heq | hgt
    · rcases hz with hz₂ | ⟨y, ⟨hy₁, -⟩, rfl⟩
      · exact (hmiss₂ hlt hz₂).elim
      · simp only [rawCompSurface, ite_eq_left hlt, smul_smul]
        norm_num
        exact S₁.filling.isFramedSurface.f_eq_zero y hy₁
    · have hs := hseam z (by linarith) (by linarith)
      rw [hs.1]
      exact ℓ₁.f_eq_zero z (hs.2.mp hz)
    · rcases hz with hz₂ | ⟨y, ⟨-, hycb⟩, rfl⟩
      · simp only [rawCompSurface, ite_eq_right (not_lt.mpr hgt.le)]
        exact S₂.filling.isFramedSurface.f_eq_zero z hz₂
      · exfalso
        have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hycb
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hgt
        linarith
  have hgerm_at (z : E4) (hz : z ∈ (rawCompSurface S₁ S₂).carrier) :
      (∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ (rawCompSurface S₁ S₂).f w) ∧
      (∀ᶠ w in 𝓝 z, (rawCompSurface S₁ S₂).f w = 0 →
        w ∈ (rawCompSurface S₁ S₂).carrier ∨ w ∈ ball (0 : E4) (1 / 4)) ∧
      Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E2) (rawCompSurface S₁ S₂).f z) := by
    rcases lt_trichotomy ‖z‖ (1 / 2) with hlt | heq | hgt
    · have h2z_mem : (2 : ℝ) • z ∈ S₁.filling.surface.carrier := by
        rcases hz with hz₂ | ⟨y, ⟨hy₁, -⟩, rfl⟩
        · exact (hmiss₂ hlt hz₂).elim
        · simpa [smul_smul] using hy₁
      have hev : (rawCompSurface S₁ S₂).f =ᶠ[𝓝 z]
          fun w => S₁.filling.surface.f ((2 : ℝ) • w) :=
        eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt)
          fun w hw => ite_eq_left hw
      have hsm1_ev := eventually_nhdsSet_iff_forall.mp S₁.filling.isFramedSurface.smooth _ h2z_mem
      have hsm1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S₁.filling.surface.f ((2 : ℝ) • z) :=
        hsm1_ev.self_of_nhds
      have hsm : ∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ (rawCompSurface S₁ S₂).f w := by
        filter_upwards [hev.eventually_nhds,
          (continuous_const_smul (2 : ℝ)).continuousAt.eventually hsm1_ev] with w hwev hwsm
        exact (hwsm.comp w (scaleDiffeo 2 two_pos).contMDiff.contMDiffAt).congr_of_eventuallyEq
          hwev
      have hsubm : Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E2) (rawCompSurface S₁ S₂).f z) := by
        rw [hev.mfderiv_eq]
        have hcomp : mfderiv (𝓡 4) 𝓘(ℝ, E2) (fun w => S₁.filling.surface.f ((2 : ℝ) • w)) z =
            (mfderiv (𝓡 4) 𝓘(ℝ, E2) S₁.filling.surface.f ((2 : ℝ) • z)).comp
              (mfderiv (𝓡 4) (𝓡 4) (scaleDiffeo 2 two_pos) z) :=
          mfderiv_comp z (hsm1.mdifferentiableAt (by simp))
            ((scaleDiffeo 2 two_pos).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        rw [hcomp]
        obtain ⟨e, he⟩ := ((scaleDiffeo 2 two_pos).isLocalDiffeomorph z).isInvertible_mfderiv
          (by simp)
        rw [← he]
        exact (S₁.filling.isFramedSurface.submersion _ h2z_mem).comp e.surjective
      have hzer1 := eventually_nhdsSet_iff_forall.mp S₁.filling.isFramedSurface.zeros _ h2z_mem
      have hzer : ∀ᶠ w in 𝓝 z, (rawCompSurface S₁ S₂).f w = 0 →
          w ∈ (rawCompSurface S₁ S₂).carrier ∨ w ∈ ball (0 : E4) (1 / 4) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt,
          ((continuous_const_smul (2 : ℝ)).continuousAt.eventually hzer1)] with w hw hwz h0
        have h0' : S₁.filling.surface.f ((2 : ℝ) • w) = 0 := by
          simpa only [rawCompSurface, ite_eq_left hw] using h0
        rcases hwz h0' with hmem | hhole
        · refine .inl (.inr ⟨(2 : ℝ) • w, ⟨hmem, ?_⟩, by dsimp only; rw [smul_smul]; norm_num⟩)
          rw [mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
        · obtain ⟨j, u, hu, hju⟩ := mem_iUnion.mp hhole
          have hj : j = S₁.inputIndex := Fin.ext (by have := j.isLt; have := S₁.one; omega)
          subst hj
          have hch := S₁.input_chart.self_of_nhdsSet u (ball_subset_closedBall hu)
          change S₁.filling.chart S₁.inputIndex u = (1 / 2 : ℝ) • u at hch
          rw [hch] at hju
          have hnw : ‖w‖ < 1 / 4 := by
            have h1 := congrArg norm hju
            simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
            have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
            linarith
          exact .inr (mem_ball_zero_iff.mpr hnw)
      exact ⟨hsm, hzer, hsubm⟩
    · have hopen : IsOpen {w : E4 | 1 / 2 - η < ‖w‖ ∧ ‖w‖ < 1 / 2 + η} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hz_mem : z ∈ {w : E4 | 1 / 2 - η < ‖w‖ ∧ ‖w‖ < 1 / 2 + η} := ⟨by linarith, by linarith⟩
      have hev : (rawCompSurface S₁ S₂).f =ᶠ[𝓝 z] ℓ₁.f :=
        eventually_of_mem (hopen.mem_nhds hz_mem) fun w hw => (hseam w hw.1 hw.2).1
      have hzc : z ∈ ℓ₁.cone := (hseam z (by linarith) (by linarith)).2.mp hz
      have hsm : ∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ (rawCompSurface S₁ S₂).f w := by
        filter_upwards [hev.eventually_nhds,
          eventually_nhdsSet_iff_forall.mp ℓ₁.smooth z hzc] with w hwev hwsm
        exact hwsm.contMDiffAt.congr_of_eventuallyEq hwev
      have hsubm : Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E2) (rawCompSurface S₁ S₂).f z) := by
        rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
        exact ℓ₁.submersion z hzc
      have hzer : ∀ᶠ w in 𝓝 z, (rawCompSurface S₁ S₂).f w = 0 →
          w ∈ (rawCompSurface S₁ S₂).carrier ∨ w ∈ ball (0 : E4) (1 / 4) := by
        filter_upwards [hopen.mem_nhds hz_mem,
          eventually_nhdsSet_iff_forall.mp ℓ₁.zeros z hzc] with w hw hwz h0
        have h0' : ℓ₁.f w = 0 := (hseam w hw.1 hw.2).1.symm.trans h0
        exact .inl ((hseam w hw.1 hw.2).2.mpr (hwz h0'))
      exact ⟨hsm, hzer, hsubm⟩
    · have hz₂ : z ∈ S₂.filling.surface.carrier := by
        rcases hz with hz₂ | ⟨y, ⟨-, hycb⟩, rfl⟩
        · exact hz₂
        · exfalso
          have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hycb
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hgt
          linarith
      have hev : (rawCompSurface S₁ S₂).f =ᶠ[𝓝 z] S₂.filling.surface.f :=
        eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
          fun w hw => ite_eq_right (not_lt.mpr hw.le)
      have hsm : ∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ (rawCompSurface S₁ S₂).f w := by
        filter_upwards [hev.eventually_nhds,
          eventually_nhdsSet_iff_forall.mp S₂.filling.isFramedSurface.smooth z hz₂] with w hwev hwsm
        exact hwsm.congr_of_eventuallyEq hwev
      have hsubm : Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E2) (rawCompSurface S₁ S₂).f z) := by
        rw [hev.mfderiv_eq]
        exact S₂.filling.isFramedSurface.submersion z hz₂
      have hzer : ∀ᶠ w in 𝓝 z, (rawCompSurface S₁ S₂).f w = 0 →
          w ∈ (rawCompSurface S₁ S₂).carrier ∨ w ∈ ball (0 : E4) (1 / 4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt,
          eventually_nhdsSet_iff_forall.mp S₂.filling.isFramedSurface.zeros z hz₂]
          with w hw hwz h0
        have h0' : S₂.filling.surface.f w = 0 := by
          simpa only [rawCompSurface, ite_eq_right (not_lt.mpr hw.le)] using h0
        rcases hwz h0' with hmem | hhole
        · exact .inl (.inl hmem)
        · exfalso
          obtain ⟨j, u, hu, hju⟩ := mem_iUnion.mp hhole
          have hj : j = S₂.inputIndex := Fin.ext (by have := j.isLt; have := S₂.one; omega)
          subst hj
          have hch := S₂.input_chart.self_of_nhdsSet u (ball_subset_closedBall hu)
          change S₂.filling.chart S₂.inputIndex u = (1 / 2 : ℝ) • u at hch
          rw [hch] at hju
          have h1 := congrArg norm hju
          simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
          have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
          linarith
      exact ⟨hsm, hzer, hsubm⟩
  refine ⟨hclosed, hdisj, hf0, ?_, ?_, fun z hz => (hgerm_at z hz).2.2⟩
  · rw [eventually_nhdsSet_iff_forall]
    exact fun z hz => (hgerm_at z hz).1
  · rw [eventually_nhdsSet_iff_forall]
    exact fun z hz => (hgerm_at z hz).2.1

open Classical in
/-- The raw one-input ball filling obtained by substituting `S₁` into `S₂` (with incoming
ball of radius `1/4`). -/
def rawComp {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    BallFilling (fun _ => Unit) ℓ₂ where
  n := 1
  chart _ y := (1 / 4 : ℝ) • y
  link _ := ℓ₀
  label _ := ()
  surface := rawCompSurface S₁ S₂
  isBallChart _ := isBallChart_smul (1 / 4) (by norm_num)
  disjoint := Subsingleton.pairwise
  isFramedSurface := by
    have hhole : (⋃ _ : Fin 1, (fun y : E4 => (1 / 4 : ℝ) • y) '' ball (0 : E4) 1) =
        ball (0 : E4) (1 / 4) := by
      ext z
      simp only [mem_iUnion, mem_image, mem_ball_zero_iff, exists_const]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        linarith
      · intro hz
        refine ⟨(4 : ℝ) • z, ?_, by rw [smul_smul]; norm_num⟩
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        linarith
    rw [hhole]
    exact isFramedSurface_rawComp S₁ S₂
  collar _ := by
    obtain ⟨δ₁, hδ₁, hδ₁_le, _, hcol₁, _⟩ := exists_inner_collar_data S₁
    obtain ⟨_, _, _, _, _, hmiss₂⟩ := exists_inner_collar_data S₂
    have hopen : IsOpen {y : E4 | 1 - δ₁ < ‖y‖ ∧ ‖y‖ < 1 + δ₁} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hsub : sphere (0 : E4) 1 ⊆ {y : E4 | 1 - δ₁ < ‖y‖ ∧ ‖y‖ < 1 + δ₁} := fun y hy => by
      have h1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
      exact ⟨by linarith, by linarith⟩
    refine eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy => ?_
    have hq_lt : ‖(1 / 4 : ℝ) • y‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith [hy.2]
    have h2q : (2 : ℝ) • ((1 / 4 : ℝ) • y) = (1 / 2 : ℝ) • y := by
      rw [smul_smul]; norm_num
    have hnh : ‖(1 / 2 : ℝ) • y‖ = (1 / 2 : ℝ) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hc₁ := hcol₁ (z := (1 / 2 : ℝ) • y) (by linarith [hy.1]) (by linarith [hy.2])
    refine ⟨?_, fun h1 => ?_⟩
    · simp only [rawCompSurface, ite_eq_left hq_lt, h2q]
      exact hc₁.1.trans (ℓ₀.f_smul (1 / 2) (by norm_num) y)
    · simp only [rawCompSurface, mem_union]
      rw [or_iff_right (hmiss₂ hq_lt)]
      constructor
      · rintro ⟨w, ⟨hw₁, -⟩, hweq⟩
        have hw : w = (1 / 2 : ℝ) • y := by
          have h := congrArg ((2 : ℝ) • ·) hweq
          simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
            show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using h
        rw [hw] at hw₁
        exact (ℓ₀.smul_mem_cone (1 / 2) (by norm_num) y).mp ((hc₁.2 (by linarith)).mp hw₁)
      · intro hyc
        refine ⟨(1 / 2 : ℝ) • y, ⟨(hc₁.2 (by linarith)).mpr
          ((ℓ₀.smul_mem_cone (1 / 2) (by norm_num) y).mpr hyc), ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff, hnh]
          linarith [hy.2]
        · dsimp only; rw [smul_smul]; norm_num
  end_eq := by
    filter_upwards [S₂.filling.end_eq,
      (isCompact_closedBall (0 : E4) (1 / 2)).compl_mem_cocompact] with z hz hnz
    have hgt : 1 / 2 < ‖z‖ := lt_of_not_ge fun h => hnz (mem_closedBall_zero_iff.mpr h)
    refine ⟨?_, ?_⟩
    · simp only [rawCompSurface, ite_eq_right (not_lt.mpr hgt.le)]
      exact hz.1
    · simp only [rawCompSurface, mem_union]
      have hnot : z ∉ (fun y : E4 => (1 / 2 : ℝ) • y) ''
          (S₁.filling.surface.carrier ∩ closedBall (0 : E4) 1) := by
        rintro ⟨y, ⟨-, hycb⟩, rfl⟩
        have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hycb
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hgt
        linarith
      exact (or_iff_left hnot).trans hz.2

open Classical in
/-- `rawComp S₁ S₂` is an ordered ball substitution of `S₁.filling` into `S₂.filling`
(MWW l.1045–1076; F l.1294–1302). -/
theorem rawComp_isOrderedSubst {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    S₂.filling.IsOrderedSubst S₂.inputIndex (S₂.input.symm ▸ S₁.filling) (rawComp S₁ S₂) := by
  -- Work by cases on `S₂.input` after proving the `S₂.labelled ()` version cleanly.
  have haux : (S₂.labelled ()).IsOrderedSubst S₂.inputIndex S₁.filling (rawComp S₁ S₂) := by
    have hE : IsEmpty {j : Fin (S₂.labelled (H := fun _ => Unit) ()).n // j ≠ S₂.inputIndex} :=
      ⟨fun j => j.property (Fin.ext (by
        have h1 := j.val.isLt
        have h2 : (S₂.labelled (H := fun _ => Unit) ()).n = 1 := S₂.one
        have h3 : (S₂.inputIndex : Fin S₂.filling.n).val = 0 := rfl
        omega))⟩
    let e : Fin (rawComp S₁ S₂).n ≃
        {j : Fin (S₂.labelled (H := fun _ => Unit) ()).n // j ≠ S₂.inputIndex} ⊕ Fin S₁.filling.n :=
      { toFun := fun _ => .inr S₁.inputIndex
        invFun := fun s => s.elim (fun j => hE.elim j) (fun _ => ⟨0, Nat.zero_lt_one⟩)
        left_inv := fun j => Fin.ext (by
          dsimp only
          have hna : (rawComp S₁ S₂).n = 1 := rfl
          have := j.isLt; omega)
        right_inv := fun s => by
          rcases s with j | k
          · exact hE.elim j
          · exact congrArg Sum.inr (Fin.ext (by
              have h1 := k.isLt; have h2 := S₁.one
              change (S₁.inputIndex : Fin S₁.filling.n).val = k.val
              simp only [inputIndex]; omega)) }
    obtain ⟨δ₁, hδ₁, hδ₁_le, hch₁, _, hmiss₁⟩ := exists_inner_collar_data S₁
    obtain ⟨δ₂, hδ₂, hδ₂_le, hch₂, hcol₂, hmiss₂⟩ := exists_inner_collar_data S₂
    obtain ⟨_, r₁, hr₁, hcone₁⟩ := S₁.inUnitBall
    set η : ℝ := min ((1 - r₁) / 4) (δ₂ / 2)
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    refine ⟨e, ?_, fun j => hE.elim j, fun j => ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have hna : (rawComp S₁ S₂).n = 1 := rfl
      have := a.isLt; have := b.isLt; omega
    · have hj : j = S₁.inputIndex := Fin.ext (by have := j.isLt; have := S₁.one; omega)
      subst hj
      refine ⟨Sigma.ext (S₁.link_eq_source S₁.inputIndex).symm (heq_of_eq rfl), ?_⟩
      refine eventually_of_mem (isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball
        (show (1 : ℝ) < 1 + δ₁ by linarith))) fun y hy => ?_
      have hny : ‖y‖ < 1 + δ₁ := mem_ball_zero_iff.mp hy
      have hc1 : S₁.filling.chart S₁.inputIndex y = (1 / 2 : ℝ) • y := hch₁ (by linarith)
      have hc2 : S₂.filling.chart S₂.inputIndex ((1 / 2 : ℝ) • y) =
          (1 / 2 : ℝ) • ((1 / 2 : ℝ) • y) := by
        refine hch₂ ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      change (1 / 4 : ℝ) • y = S₂.filling.chart S₂.inputIndex (S₁.filling.chart S₁.inputIndex y)
      rw [hc1, hc2, smul_smul]; norm_num
    · change S₂.filling.surface.carrier ∪
          (fun y : E4 => (1 / 2 : ℝ) • y) '' (S₁.filling.surface.carrier ∩ closedBall 0 1) =
        S₂.filling.surface.carrier ∪
          S₂.filling.chart S₂.inputIndex '' (S₁.filling.surface.carrier ∩ closedBall 0 1)
      congr 1
      exact image_congr fun y hy => (hch₂ (by linarith [mem_closedBall_zero_iff.mp hy.2])).symm
    · have hopen : IsOpen {z : E4 | 1 / 2 - η < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      have hsub : S₂.filling.surface.carrier ⊆ {z : E4 | 1 / 2 - η < ‖z‖} := fun z hz => by
        by_contra hle
        have hle' : ‖z‖ ≤ 1 / 2 - η := not_lt.mp hle
        exact hmiss₂ (by linarith) hz
      refine eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun z hz => ?_
      dsimp only [rawComp, rawCompSurface, labelled]
      split_ifs with hlt
      · have hη₁ : r₁ ≤ ‖(2 : ℝ) • z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have : η ≤ (1 - r₁) / 4 := min_le_left _ _
          have : 1 / 2 - η < ‖z‖ := hz
          linarith
        have hη₂ : η ≤ δ₂ / 2 := min_le_right _ _
        have hz' : 1 / 2 - η < ‖z‖ := hz
        have hc₁ := (hcone₁ ((2 : ℝ) • z) hη₁).1
        have hc₂ := (hcol₂ (z := z) (by linarith) (by linarith)).1
        exact hc₁.trans ((ℓ₁.f_smul 2 two_pos z).trans hc₂.symm)
      · rfl
    · have hopen : IsOpen {y : E4 | ‖y‖ < 1 + 2 * min δ₁ (min δ₂ η)} :=
        isOpen_lt continuous_norm continuous_const
      have hsub : S₁.filling.surface.carrier ∩ closedBall (0 : E4) 1 ⊆
          {y : E4 | ‖y‖ < 1 + 2 * min δ₁ (min δ₂ η)} := fun y hy => by
        have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy.2
        have hpos : 0 < min δ₁ (min δ₂ η) := lt_min hδ₁ (lt_min hδ₂ hη)
        change ‖y‖ < 1 + 2 * min δ₁ (min δ₂ η)
        linarith
      refine eventually_of_mem (hopen.mem_nhdsSet.mpr hsub) fun y hy => ?_
      have hm_d2 : min δ₁ (min δ₂ η) ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
      have hm_eta : min δ₁ (min δ₂ η) ≤ η := (min_le_right _ _).trans (min_le_right _ _)
      have hny : ‖y‖ < 1 + 2 * min δ₁ (min δ₂ η) := hy
      have hch : S₂.filling.chart S₂.inputIndex y = (1 / 2 : ℝ) • y := hch₂ (by linarith)
      change (rawCompSurface S₁ S₂).f (S₂.filling.chart S₂.inputIndex y) = S₁.filling.surface.f y
      rw [hch]
      dsimp only [rawCompSurface]
      split_ifs with hlt
      · rw [smul_smul]; norm_num
      · push Not at hlt
        have hny1 : 1 ≤ ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hlt
          linarith
        have hny_hi : ‖(1 / 2 : ℝ) • y‖ < 1 / 2 + δ₂ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
        have hc₂ := (hcol₂ (z := (1 / 2 : ℝ) • y) (by linarith) hny_hi).1
        have hc₁ := (hcone₁ y (hr₁.le.trans hny1)).1
        exact hc₂.trans ((ℓ₁.f_smul (1 / 2) (by norm_num) y).trans hc₁.symm)
  obtain ⟨⟨N, chart, link, label, surface, hb, hd, hf, hc, he⟩, one, input, ic, iu⟩ := S₂
  dsimp only at one input haux ⊢
  subst one
  have hlink : link = fun _ => ℓ₁ := funext fun i =>
    (congrArg link (Subsingleton.elim i ⟨0, by decide⟩)).trans input
  subst hlink
  exact haux

/-- Radial contraction diffeotopy supported in `closedBall 0 (7/8)` scaling `ball 0 (3/4)` by
`1/2`, whose inverse expands the radius-`1/4` grafted inner ball back to radius `1/2`. -/
def compDiffeotopy : Diffeotopy (𝓡 4) ∞ E4 :=
  rContract (c := Real.log 2) (a₁ := 3 / 4) (b := 7 / 8) (by norm_num) (by norm_num)

open Classical in
/-- **Canonical composition of collared spherical cobordisms** (MWW l.1045–1076;
F l.582–601, 1294–1302): substitute `S₁` into the radius-`1/2` incoming ball of `S₂`
and expand the resulting radius-`1/4` ball back to radius `1/2` by a radial diffeomorphism
supported inside `ball 0 (7/8)`. -/
def comp {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    SphericalCobordism ℓ₀ ℓ₂ :=
  let Φ : Diffeotopy (𝓡 4) ∞ E4 := compDiffeotopy
  have hK : IsCompact (closedBall (0 : E4) (7 / 8)) := isCompact_closedBall 0 (7 / 8)
  have hfix : ∀ t, ∀ y ∉ closedBall (0 : E4) (7 / 8), Φ.symm (t, y) = y := fun t y hy =>
    let h1 := rContract_eq_self (c := Real.log 2) (a₁ := 3 / 4) (b := 7 / 8)
      (by norm_num) (by norm_num) t (le_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))
    (congrArg (fun z => Φ.symm (t, z)) h1).symm.trans (Φ.symm_apply_mk_apply t y)
  have hmap : ℓ₂.toSurfaceData.IsMapOf Φ.symm.final.toEquiv ℓ₂.toSurfaceData :=
    isMapOf_of_compactSupport ℓ₂ Φ.symm hK hfix
  let F := (rawComp S₁ S₂).map Φ.symm.final
    (Φ.symm.isOrientationPreservingAt_final (by simp) stdOrientation) hmap
  have hexp : Real.exp (-(Real.log 2)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  have hchart : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
      F.chart ⟨0, Nat.zero_lt_one⟩ y = (1 / 2 : ℝ) • y := by
    refine eventually_of_mem (isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball
      (show (1 : ℝ) < 5 / 4 by norm_num))) fun y hy => ?_
    have hny : ‖y‖ < 5 / 4 := mem_ball_zero_iff.mp hy
    change Φ.symm.final ((1 / 4 : ℝ) • y) = (1 / 2 : ℝ) • y
    rw [Diffeotopy.final_symm]
    have hna : ‖(1 / 2 : ℝ) • y‖ ≤ 5 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    have hsc := rContract_final_of_le (a := 5 / 8) (a₁ := 3 / 4) (b := 7 / 8) (c := Real.log 2)
      (by norm_num) (by norm_num) (by norm_num) (Real.log_pos one_lt_two) hna
    rw [hexp, smul_smul] at hsc
    have h4 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [h4] at hsc
    exact (congrArg Φ.final.symm hsc).symm.trans (Φ.final.symm_apply_apply _)
  have hunit : F.IsInUnitBall := by
    obtain ⟨_, r₂, hr₂, hcone₂⟩ := S₂.inUnitBall
    refine ⟨fun j => ?_, max (7 / 8) r₂, max_lt (by norm_num) hr₂, fun y hy => ?_⟩
    · have hFn : F.n = 1 := rfl
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := j.isLt; omega)
      subst hj
      rintro _ ⟨y, hy, rfl⟩
      rw [hchart.self_of_nhdsSet y hy]
      exact halfBall_subset (by norm_num) ⟨y, hy, rfl⟩
    · have hy78 : (7 / 8 : ℝ) ≤ ‖y‖ := (le_max_left _ _).trans hy
      have hyr₂ : r₂ ≤ ‖y‖ := (le_max_right _ _).trans hy
      have hΦy : Φ.final y = y := (Φ.final_apply y).trans
        (rContract_eq_self (c := Real.log 2) (a₁ := 3 / 4) (b := 7 / 8)
          (by norm_num) (by norm_num) 1 hy78)
      have hsym : Φ.symm.final.toEquiv.symm y = y := by
        change Φ.symm.final.symm y = y
        rw [Diffeotopy.final_symm, Diffeomorph.symm_symm]
        exact hΦy
      simp only [F, Filling.map_surface, SurfaceData.map_f, SurfaceData.mem_map_carrier, hsym]
      have hgt : 1 / 2 < ‖y‖ := by linarith
      refine ⟨?_, ?_⟩
      · simp only [rawComp, rawCompSurface, ite_eq_right (not_lt.mpr hgt.le)]
        exact (hcone₂ y hyr₂).1
      · simp only [rawComp, rawCompSurface, mem_union]
        have hnot : y ∉ (fun z : E4 => (1 / 2 : ℝ) • z) ''
            (S₁.filling.surface.carrier ∩ closedBall (0 : E4) 1) := by
          rintro ⟨z, ⟨-, hzcb⟩, rfl⟩
          have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hzcb
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hgt
          linarith
        exact (or_iff_left hnot).trans (hcone₂ y hyr₂).2
  { filling := F
    one := rfl
    input := rfl
    input_chart := hchart
    inUnitBall := hunit }

/-- `(S₁.comp S₂).filling` is ambiently isotopic to `rawComp S₁ S₂` (MWW l.1045–1076). -/
theorem comp_filling_isotopic_rawComp {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    (S₁.comp S₂).filling.Isotopic (rawComp S₁ S₂) := by
  let Φ : Diffeotopy (𝓡 4) ∞ E4 := compDiffeotopy
  have hK : IsCompact (closedBall (0 : E4) (7 / 8)) := isCompact_closedBall 0 (7 / 8)
  have hfix : ∀ t, ∀ y ∉ closedBall (0 : E4) (7 / 8), Φ.symm (t, y) = y := fun t y hy =>
    let h1 := rContract_eq_self (c := Real.log 2) (a₁ := 3 / 4) (b := 7 / 8)
      (by norm_num) (by norm_num) t (le_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h))
    (congrArg (fun z => Φ.symm (t, z)) h1).symm.trans (Φ.symm_apply_mk_apply t y)
  have hmap : ℓ₂.toSurfaceData.IsMapOf Φ.symm.final.toEquiv ℓ₂.toSurfaceData :=
    isMapOf_of_compactSupport ℓ₂ Φ.symm hK hfix
  exact ⟨Φ.symm.symm, (Equiv.refl (Fin (rawComp S₁ S₂).n)).symm,
    (Filling.isotopicAlong_map_of_compactSupport (F := rawComp S₁ S₂) Φ.symm hK hfix hmap).symm⟩

open Classical in
/-- Capping off the empty inner ball of `rawComp S₁ S₂` when `S₁` is nullary gives a
nullary ball filling obtained by substituting `S₁.capEmpty` into `S₂.filling`. -/
def rawCompCapEmpty {ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism FramedLink.empty ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    BallFilling (fun _ => Unit) ℓ₂ where
  n := 0
  chart := Fin.elim0
  link := Fin.elim0
  label := Fin.elim0
  surface := rawCompSurface S₁ S₂
  isBallChart i := i.elim0
  disjoint i := i.elim0
  isFramedSurface := by
    have hraw := isFramedSurface_rawComp S₁ S₂
    obtain ⟨r, hr, hclear⟩ := S₁.exists_empty_inner_clearance
    obtain ⟨_, _, _, _, _, hmiss₂⟩ := exists_inner_collar_data S₂
    set r' : ℝ := min (r / 2) (1 / 2)
    have hr' : 1 / 4 < r' := lt_min (by linarith) (by norm_num)
    have hdisj : Disjoint (rawCompSurface S₁ S₂).carrier (ball (0 : E4) r') := by
      rw [disjoint_left]
      rintro z (hz₂ | ⟨y, ⟨hy₁, -⟩, rfl⟩) hzb
      · have hnz : ‖z‖ < r' := mem_ball_zero_iff.mp hzb
        have hle : r' ≤ 1 / 2 := min_le_right _ _
        exact hmiss₂ (hnz.trans_le hle) hz₂
      · have hnz : ‖(1 / 2 : ℝ) • y‖ < r' := mem_ball_zero_iff.mp hzb
        have hle : r' ≤ r / 2 := min_le_left _ _
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hnz
        exact disjoint_left.mp hclear hy₁ (mem_ball_zero_iff.mpr (by linarith))
    refine ⟨hraw.isClosed, by simp, hraw.f_eq_zero, hraw.smooth, ?_, hraw.submersion⟩
    have hopen : IsOpen (closedBall (0 : E4) (1 / 4))ᶜ := isClosed_closedBall.isOpen_compl
    have hsub : (rawCompSurface S₁ S₂).carrier ⊆ (closedBall (0 : E4) (1 / 4))ᶜ := fun z hz hzb =>
      disjoint_left.mp hdisj hz (closedBall_subset_ball hr' hzb)
    filter_upwards [hraw.zeros, hopen.mem_nhdsSet.mpr hsub] with z hz hzc h0
    rcases hz h0 with h | h
    · exact .inl h
    · exact (hzc (ball_subset_closedBall h)).elim
  collar i := i.elim0
  end_eq := (rawComp S₁ S₂).end_eq

/-- `rawCompCapEmpty S₁ S₂` is a ball substitution of `S₁.capEmpty` into `S₂.filling`
(MWW l.1045–1076; F l.1294–1302). -/
theorem rawCompCapEmpty_isSubst {ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism FramedLink.empty ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    S₂.filling.IsSubst S₂.inputIndex (S₂.input.symm ▸ S₁.capEmpty) (rawCompCapEmpty S₁ S₂) := by
  obtain ⟨_, _, _, _, hcar, hfout, hfin⟩ := rawComp_isOrderedSubst S₁ S₂
  have hE : IsEmpty {j : Fin S₂.filling.n // j ≠ S₂.inputIndex} :=
    ⟨fun j => j.property (Fin.ext (by
      have h1 := j.val.isLt; have h2 := S₂.one
      change j.val.val = (S₂.inputIndex : Fin S₂.filling.n).val
      simp only [inputIndex]; omega))⟩
  have hcap_n : (S₂.input.symm ▸ S₁.capEmpty : BallFilling (fun _ => Unit) _).n = 0 := by
    have : ∀ (ℓ' : FramedLink) (heq : ℓ₁ = ℓ'),
        (heq ▸ S₁.capEmpty : BallFilling (fun _ => Unit) ℓ').n = 0 := by
      rintro _ rfl; rfl
    exact this _ S₂.input.symm
  have hcap_surf : (S₂.input.symm ▸ S₁.capEmpty : BallFilling (fun _ => Unit) _).surface =
      (S₂.input.symm ▸ S₁.filling : BallFilling (fun _ => Unit) _).surface := by
    have : ∀ (ℓ' : FramedLink) (heq : ℓ₁ = ℓ'),
        (heq ▸ S₁.capEmpty : BallFilling (fun _ => Unit) ℓ').surface =
        (heq ▸ S₁.filling : BallFilling (fun _ => Unit) ℓ').surface := by
      rintro _ rfl; rfl
    exact this _ S₂.input.symm
  have hE2 : IsEmpty (Fin (S₂.input.symm ▸ S₁.capEmpty : BallFilling (fun _ => Unit) _).n) :=
    ⟨fun j => by have := j.isLt; omega⟩
  have hE0 : IsEmpty (Fin (rawCompCapEmpty S₁ S₂).n) := ⟨fun j => j.elim0⟩
  have : IsEmpty {j : Fin S₂.filling.n // j ≠ S₂.inputIndex} := hE
  have : IsEmpty (Fin (S₂.input.symm ▸ S₁.capEmpty : BallFilling (fun _ => Unit) _).n) := hE2
  refine ⟨Equiv.equivOfIsEmpty _ _, fun j => hE.elim j, fun j => hE2.elim j, ?_, ?_, ?_⟩
  · change (rawCompSurface S₁ S₂).carrier = _
    rw [hcap_surf]
    exact hcar
  · exact hfout
  · rw [hcap_surf]
    exact hfin

/-- `(S₁.comp S₂).capEmpty` is ambiently isotopic to `rawCompCapEmpty S₁ S₂`
(MWW l.1045–1076; F l.1294–1302). -/
theorem capEmpty_comp_isotopic_rawCompCapEmpty {ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism FramedLink.empty ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂) :
    (S₁.comp S₂).capEmpty.Isotopic (rawCompCapEmpty S₁ S₂) := by
  obtain ⟨Φ, _, hsupp, _, _, hcar, hgerm⟩ := comp_filling_isotopic_rawComp S₁ S₂
  exact ⟨Φ, Equiv.refl _, hsupp, fun i => i.elim0, fun i => i.elim0, hcar, hgerm⟩

/-- `S.capEmpty` lies in the unit ball because `S.inUnitBall` holds (MWW l.1070–1076). -/
theorem capEmpty_isInUnitBall {dst : FramedLink}
    (S : SphericalCobordism FramedLink.empty dst) : S.capEmpty.IsInUnitBall :=
  ⟨fun i => i.elim0, S.inUnitBall.2⟩

end Movie.SphericalCobordism

/-! ### Section 5: `SphericalFunctoriality`, exterior-shell independence for `n ≤ 1`,
and all five `KhovanovLasagnaLaws` in the `n ≤ 1` sector -/

/-- The functorial spherical cobordism properties of `FunctorialGl2Theory` needed to
assemble the `n ≤ 1` Khovanov lasagna laws (MWW Theorem 5.2, l.1035–1125;
F l.1287–1302).

* `emptyDiagram`: the chosen diagram of the empty link is the reduced foam vacuum.
* `radial_id`: the radial product cobordism acts by the identity (obtainable from a
  stationary zero-degree presentation via `FunctorialGl2Theory.cobordismMap_radial_of_reading`).
* `comp_map`: canonical composition of spherical cobordisms composes the induced maps.
* `filling_isotopic`: ambient isotopy of one-input spherical cobordism fillings (allowing
  motion of the inner ball, such as the `π₁(SO(4))` twist) preserves `cobordismMap`. -/
structure SphericalFunctoriality {k : Type} [Field k] (T : FunctorialGl2Theory k) where
  emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum
  radial_id : ∀ ℓ : FramedLink, T.cobordismMap (SphericalCobordism.radial ℓ) = LinearMap.id
  comp_map : ∀ {ℓ₀ ℓ₁ ℓ₂ : FramedLink}
    (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂),
    T.cobordismMap (S₁.comp S₂) = (T.cobordismMap S₂).comp (T.cobordismMap S₁)
  filling_isotopic : ∀ {ℓ₀ ℓ₁ : FramedLink} {S₁ S₂ : SphericalCobordism ℓ₀ ℓ₁},
    S₁.filling.Isotopic S₂.filling → T.cobordismMap S₁ = T.cobordismMap S₂

namespace SphericalFunctoriality

open KhovanovBallReading

variable {k : Type} [Field k] {T : FunctorialGl2Theory k} (F : SphericalFunctoriality T)

/-- **Nullary exterior-shell independence** (MWW l.1089–1095; F l.1294–1302): any two nullary
spherical cobordisms presenting the same nullary ball filling induce the exact same
linear evaluation map. -/
theorem ofNullaryShell_evaluate_eq {ℓ : FramedLink} {B : BallFilling (fun _ => Unit) ℓ}
    (hn : B.n = 0) {S₁ S₂ : SphericalCobordism FramedLink.empty ℓ}
    (h₁ : S₁.presentsBall (Filling.emptyBall (fun _ => Option (Fin B.n)))
      { B with label := fun i => some i })
    (h₂ : S₂.presentsBall (Filling.emptyBall (fun _ => Option (Fin B.n)))
      { B with label := fun i => some i }) :
    (ofNullaryShell T hn S₁ F.emptyDiagram).evaluate =
      (ofNullaryShell T hn S₂ F.emptyDiagram).evaluate := by
  have hiso : S₁.filling.Isotopic S₂.filling :=
    SphericalCobordism.presentsBall_empty_filling_isotopic h₁ h₂
  have hmap : T.cobordismMap S₁ = T.cobordismMap S₂ := F.filling_isotopic hiso
  exact congrArg (fun f => f.comp (T.nullarySplit B hn F.emptyDiagram).toLinearMap) hmap

include F in
/-- **One-input exterior-shell independence** (MWW l.1089–1095; F l.1294–1302): any two
one-input spherical cobordisms presenting the same tagged one-input ball filling induce
the exact same linear evaluation map. -/
theorem ofOneInputShell_evaluate_eq {ℓ : FramedLink} {B : BallFilling (fun _ => Unit) ℓ}
    (hn : B.n = 1) {S₁ S₂ : SphericalCobordism (B.link ⟨0, by omega⟩) ℓ}
    (h₁ : S₁.presentsBall
      ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
        (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
      { B with label := fun i => some i })
    (h₂ : S₂.presentsBall
      ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
        (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
      { B with label := fun i => some i }) :
    (ofOneInputShell T hn S₁).evaluate = (ofOneInputShell T hn S₂).evaluate := by
  have hiso : S₁.filling.Isotopic S₂.filling :=
    SphericalCobordism.presentsBall_radial_filling_isotopic hn h₁ h₂
  have hmap : T.cobordismMap S₁ = T.cobordismMap S₂ := F.filling_isotopic hiso
  exact congrArg (fun f : T.linkHomology (B.link ⟨0, by omega⟩) →ₗ[k] T.linkHomology ℓ =>
    f.comp (ofOneInputShell T hn S₁).split.toLinearMap) hmap

/-- **Law 1 — Empty vacuum law** (MWW l.1045–1052, Theorem 5.2; F l.1287–1302):
the empty ball filling evaluates to the reduced vacuum class. -/
theorem nullaryEval_emptyBall :
    nullaryEval T F.emptyDiagram (Filling.emptyBall T.linkHomology) rfl =
      (T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass := by
  let E : BallFilling (fun _ => Unit) FramedLink.empty :=
    (Filling.emptyBall T.linkHomology).geometry
  have hEn : E.n = 0 := rfl
  have hrad : (SphericalCobordism.radial FramedLink.empty).presentsBall
      (Filling.emptyBall (fun _ => Option (Fin E.n))) { E with label := fun i => some i } := by
    have hsubst := SphericalCobordism.radial_empty_graft (H := fun _ => Option (Fin E.n)) none
    have hiso : (Filling.emptyBall (fun _ => Option (Fin E.n))).Isotopic
        { E with label := fun i => some i } := by
      refine ⟨Diffeotopy.refl (𝓡 4) ∞ E4, Equiv.refl _,
        ⟨∅, isCompact_empty, fun _ _ _ => Diffeotopy.refl_apply _⟩,
        fun i => i.elim0, fun i => i.elim0,
        by simp [E, Filling.emptyBall, Filling.empty, BallFilling.geometry],
        Eventually.of_forall fun _ => by
          simp [E, Filling.emptyBall, Filling.empty, BallFilling.geometry]⟩
    exact SphericalCobordism.presentsBall_of_labelledSubst _ _ _ _
      (hsubst.imp fun _ h => h.2) hiso
  have heq := F.ofNullaryShell_evaluate_eq (B := E) hEn
    (ClosedDiskMovies.nullaryExteriorUnnormalized_presents E hEn) hrad
  have h1 := LinearMap.congr_fun heq
    (PiTensorProduct.tprod k (Filling.emptyBall T.linkHomology).label)
  have h2 := ofNullaryShell_evaluate_tprod T (F := E) hEn
    (SphericalCobordism.radial FramedLink.empty) F.emptyDiagram
    (Filling.emptyBall T.linkHomology).label
  exact h1.trans (h2.trans (by rw [F.radial_id, LinearMap.id_apply]))

include F in
/-- **Law 2 — Shell law** (MWW l.1057–1064, Theorem 5.2; F l.1294–1302):
for any spherical cobordism `S` and input class `v`, the one-input evaluation of
`S.labelled v` equals `T.cobordismMap S v`. -/
theorem oneInputEval_labelled {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ')
    (v : T.linkHomology ℓ) :
    oneInputEval T (S.labelled v) S.one = T.cobordismMap S v := by
  let B : BallFilling (fun _ => Unit) ℓ' := (S.labelled v).geometry
  have hBn : B.n = 1 := S.one
  let i₀ : Fin B.n := ⟨0, by omega⟩
  have hself : S.presentsBall
      ((SphericalCobordism.radial ℓ).labelled (H := fun _ => Option (Fin B.n)) (some i₀))
      { B with label := fun i => some i } := by
    obtain ⟨G, hsubst, hG⟩ := S.presentsBall_self (n := B.n) i₀
    have hlab : (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).Isotopic
        { B with label := fun i => some i } := by
      refine ⟨Diffeotopy.refl (𝓡 4) ∞ E4, Equiv.refl _,
        ⟨∅, isCompact_empty, fun _ _ _ => Diffeotopy.refl_apply _⟩, fun i => ?_,
        fun _ => Eventually.of_forall fun _ => by
          simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq]; rfl,
        by simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, image_id]; rfl,
        Eventually.of_forall fun _ => by
          simp only [Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq]; rfl⟩
      have hSn : (S.labelled (H := fun _ => Option (Fin B.n)) (some i₀)).n = 1 := S.one
      have hi : i = i₀ := Fin.ext (by have := i.isLt; omega)
      subst hi
      rfl
    exact ⟨G, hsubst, hG.trans hlab⟩
  have heq := F.ofOneInputShell_evaluate_eq (B := B) hBn
    (ClosedDiskMovies.oneInputExterior_presents B hBn) hself
  have h1 := LinearMap.congr_fun heq (PiTensorProduct.tprod k (S.labelled v).label)
  exact h1.trans (ofOneInputShell_evaluate_tprod T hBn S (S.labelled v).label)

include F in
/-- **Law 3 — Radial unit law** (MWW Definition 5.1, fifth item; Theorem 5.2; F l.1287–1302):
any radial ball filling with label `v` evaluates to `v`. -/
theorem oneInputEval_of_isRadial {ℓ : FramedLink} (G : BallFilling T.linkHomology ℓ)
    (v : T.linkHomology ℓ) (h : G.IsRadial v) :
    oneInputEval T G h.1 = v := by
  have hgn : G.geometry.n = 1 := h.1
  have hgeom_rad : G.geometry.IsRadial () := by
    obtain ⟨hn, r, hr, htag, hch, hcar, hgerm⟩ := h
    have hl : G.geometry.link ⟨0, by omega⟩ = ℓ := congrArg Sigma.fst htag
    exact ⟨hn, r, hr, Sigma.ext hl (heq_of_eq rfl), hch, hcar, hgerm⟩
  have hiso_rad : G.geometry.Isotopic (SphericalCobordism.radial ℓ).filling :=
    BallFilling.IsRadial.isotopic_radial hgeom_rad
  have htag : G.tag ⟨0, by have := h.1; omega⟩ = ⟨ℓ, v⟩ := h.2.choose_spec.2.1
  have hlink : G.geometry.link ⟨0, by omega⟩ = ℓ := congrArg Sigma.fst htag
  have hlabel_eq : HEq (G.label ⟨0, by have := h.1; omega⟩) v := (Sigma.ext_iff.mp htag).2
  let S := ClosedDiskMovies.oneInputExterior G.geometry h.1
  have hS_iso : S.filling.Isotopic (SphericalCobordism.radial ℓ).filling :=
    ((SphericalCobordism.presentsBall_radial_iff G.geometry h.1 S).mp
      (ClosedDiskMovies.oneInputExterior_presents G.geometry h.1)).trans hiso_rad
  have haux : ∀ (ℓ' : FramedLink) (heq : ℓ' = ℓ) (S₀ : SphericalCobordism ℓ' ℓ)
      (w : T.linkHomology ℓ'),
      S₀.filling.Isotopic (SphericalCobordism.radial ℓ).filling → HEq w v →
      T.cobordismMap S₀ w = v := by
    rintro _ rfl S₀ w hiso hw
    rw [eq_of_heq hw, F.filling_isotopic hiso, F.radial_id, LinearMap.id_apply]
  exact (oneInputEval_eq T G h.1).trans
    (haux (G.geometry.link ⟨0, by omega⟩) hlink S _ hS_iso hlabel_eq)

/-- **Law 4a — Signed isotopy invariance for `n = 0`** (MWW Theorem 5.2; F l.203–207, 1287–1302):
signed ambient isotopy of nullary ball fillings preserves `nullaryEval` with sign `ε`. -/
theorem nullaryEval_signedIsotopy {ℓ : FramedLink}
    (G G' : BallFilling T.linkHomology ℓ) (hn : G.n = 0) (hn' : G'.n = 0) {ε : ℤˣ}
    (h : G.SignedIsotopy T.linkGrade G' ε) :
    nullaryEval T F.emptyDiagram G hn =
      ((ε : ℤ) : k) • nullaryEval T F.emptyDiagram G' hn' := by
  obtain ⟨rfl, hiso⟩ := h.sign_eq_one_of_le_one (by omega)
  simp only [Units.val_one, Int.cast_one, one_smul, nullaryEval_eq]
  obtain ⟨Φ, e, hm⟩ := hiso
  have hgeom : G.geometry.Isotopic G'.geometry := ⟨Φ, e, hm.mapLabels (fun _ _ => ())⟩
  let S := ClosedDiskMovies.nullaryExteriorUnnormalized G.geometry hn
  let S' := ClosedDiskMovies.nullaryExteriorUnnormalized G'.geometry hn'
  have hS : S.capEmpty.Isotopic G.geometry :=
    (SphericalCobordism.presentsBall_empty_iff S _).mp
      (ClosedDiskMovies.nullaryExteriorUnnormalized_presents G.geometry hn)
  have hS' : S'.capEmpty.Isotopic G'.geometry :=
    (SphericalCobordism.presentsBall_empty_iff S' _).mp
      (ClosedDiskMovies.nullaryExteriorUnnormalized_presents G'.geometry hn')
  have hfill : S.filling.Isotopic S'.filling :=
    (SphericalCobordism.capEmpty_isotopic_iff_filling_isotopic S S').mp
      ((hS.trans hgeom).trans hS'.symm)
  exact LinearMap.congr_fun (F.filling_isotopic hfill) _

include F in
/-- **Law 4b — Signed isotopy invariance for `n = 1`** (MWW Theorem 5.2; F l.203–207, 1287–1302):
signed ambient isotopy of one-input ball fillings preserves `oneInputEval` with sign `ε`. -/
theorem oneInputEval_signedIsotopy {ℓ : FramedLink}
    (G G' : BallFilling T.linkHomology ℓ) (hn : G.n = 1) (hn' : G'.n = 1) {ε : ℤˣ}
    (h : G.SignedIsotopy T.linkGrade G' ε) :
    oneInputEval T G hn = ((ε : ℤ) : k) • oneInputEval T G' hn' := by
  obtain ⟨rfl, hiso⟩ := h.sign_eq_one_of_le_one (by omega)
  simp only [Units.val_one, Int.cast_one, one_smul]
  obtain ⟨Φ, e, hm⟩ := hiso
  let i₀ : Fin G.n := ⟨0, by omega⟩
  let i₀' : Fin G'.n := ⟨0, by omega⟩
  have hei : e i₀ = i₀' := Fin.ext (by have := (e i₀).isLt; omega)
  have htag : G'.tag i₀' = G.tag i₀ := hei ▸ hm.2.1 i₀
  have hlink : G'.geometry.link i₀' = G.geometry.link i₀ := congrArg Sigma.fst htag
  have hlabel_heq : HEq (G'.label i₀') (G.label i₀) := (Sigma.ext_iff.mp htag).2
  have hgeom : G.geometry.Isotopic G'.geometry := ⟨Φ, e, hm.mapLabels (fun _ _ => ())⟩
  let S := ClosedDiskMovies.oneInputExterior G.geometry hn
  let S' := ClosedDiskMovies.oneInputExterior G'.geometry hn'
  have hS : S.filling.Isotopic G.geometry :=
    (SphericalCobordism.presentsBall_radial_iff G.geometry hn S).mp
      (ClosedDiskMovies.oneInputExterior_presents G.geometry hn)
  have hS' : S'.filling.Isotopic G'.geometry :=
    (SphericalCobordism.presentsBall_radial_iff G'.geometry hn' S').mp
      (ClosedDiskMovies.oneInputExterior_presents G'.geometry hn')
  have hfill : S.filling.Isotopic S'.filling := (hS.trans hgeom).trans hS'.symm
  have haux : ∀ (ℓ₁ ℓ₂ : FramedLink) (hl : ℓ₂ = ℓ₁)
      (S₁ : SphericalCobordism ℓ₁ ℓ) (S₂ : SphericalCobordism ℓ₂ ℓ)
      (w₁ : T.linkHomology ℓ₁) (w₂ : T.linkHomology ℓ₂),
      S₁.filling.Isotopic S₂.filling → HEq w₂ w₁ →
      T.cobordismMap S₁ w₁ = T.cobordismMap S₂ w₂ := by
    rintro _ _ rfl S₁ S₂ w₁ w₂ hiso hw
    rw [eq_of_heq hw, F.filling_isotopic hiso]
  exact (oneInputEval_eq T G hn).trans
    ((haux _ _ hlink S S' (G.label i₀) (G'.label i₀') hfill hlabel_heq).trans
      (oneInputEval_eq T G' hn').symm)

/-- **Law 5a — Signed grafting law (`0 → 1`)** (MWW Theorem 5.2; F l.207–210, 1287–1302):
substituting a nullary unit-ball filling `G_in` into a one-input filling `G_out` agrees with
evaluating `G_in` into the input slot of `G_out` via `SphericalCobordism.comp`. -/
theorem oneInputEval_signedSubst_nullary {ℓ : FramedLink}
    (G_out : BallFilling T.linkHomology ℓ) (hnF : G_out.n = 1) (i : Fin G_out.n)
    (G_in : BallFilling T.linkHomology (G_out.link i)) (hnG : G_in.n = 0)
    (G_res : BallFilling T.linkHomology ℓ) (hnRes : G_res.n = 0) {ε : ℤˣ}
    (hG_in : G_in.IsInUnitBall) (hsubst : G_out.SignedSubst T.linkGrade i G_in G_res ε)
    (hval : nullaryEval T F.emptyDiagram G_in hnG = G_out.label i) :
    oneInputEval T G_out hnF =
      ((ε : ℤ) : k) • nullaryEval T F.emptyDiagram G_res hnRes := by
  revert G_in hnG G_res hnRes ε hG_in hsubst hval
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
  rw [hi]
  intro G_in hnG G_res hnRes ε hG_in hsubst hval
  obtain ⟨rfl, hs⟩ := hsubst.sign_eq_one_of_le_one hnF (by omega)
  let i₀ : Fin G_out.n := ⟨0, by omega⟩
  simp only [Units.val_one, Int.cast_one, one_smul]
  have hv := (nullaryEval_eq T F.emptyDiagram G_in hnG).symm.trans hval
  let S_out := ClosedDiskMovies.oneInputExterior G_out.geometry hnF
  let S_in := ClosedDiskMovies.nullaryExteriorUnnormalized G_in.geometry hnG
  let S_res := ClosedDiskMovies.nullaryExteriorUnnormalized G_res.geometry hnRes
  have hcomp := LinearMap.congr_fun (F.comp_map S_in S_out)
    ((T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass)
  rw [LinearMap.comp_apply] at hcomp
  have hS_out : S_out.filling.Isotopic G_out.geometry :=
    (SphericalCobordism.presentsBall_radial_iff G_out.geometry hnF S_out).mp
      (ClosedDiskMovies.oneInputExterior_presents G_out.geometry hnF)
  have hS_in : S_in.capEmpty.Isotopic G_in.geometry :=
    (SphericalCobordism.presentsBall_empty_iff S_in _).mp
      (ClosedDiskMovies.nullaryExteriorUnnormalized_presents G_in.geometry hnG)
  have hS_res : S_res.capEmpty.Isotopic G_res.geometry :=
    (SphericalCobordism.presentsBall_empty_iff S_res _).mp
      (ClosedDiskMovies.nullaryExteriorUnnormalized_presents G_res.geometry hnRes)
  obtain ⟨Φ, eF, hF_along⟩ := hS_out
  have heF : eF S_out.inputIndex = i₀ :=
    Fin.ext (by have hgn : G_out.geometry.n = 1 := hnF; have := (eF S_out.inputIndex).isLt; omega)
  have hs_geom : G_out.geometry.IsSubst i₀ G_in.geometry G_res.geometry :=
    hs.imp fun _ h => h.mapLabels (fun _ _ => ())
  have hs_geom' : G_out.geometry.IsSubst (eF S_out.inputIndex)
      (heF.symm ▸ G_in.geometry) G_res.geometry := by
    have : ∀ (j : Fin G_out.geometry.n) (hj : j = i₀),
        G_out.geometry.IsSubst j (hj.symm ▸ G_in.geometry) G_res.geometry := by
      rintro _ rfl; exact hs_geom
    exact this _ heF
  have hlink_F : G_out.geometry.link (eF S_out.inputIndex) = S_out.filling.link S_out.inputIndex :=
    congrArg Sigma.fst (hF_along.2.1 S_out.inputIndex)
  have hG_in_cast_iso : (S_out.input.symm ▸ S_in.capEmpty :
        BallFilling (fun _ => Unit) (S_out.filling.link S_out.inputIndex)).Isotopic
      (hlink_F ▸ (heF.symm ▸ G_in.geometry)) := by
    have : ∀ (j : Fin G_out.geometry.n) (hj : j = i₀)
        (ℓ₁ : FramedLink) (hl₁ : G_out.geometry.link i₀ = ℓ₁)
        (hl₂ : G_out.geometry.link j = ℓ₁),
        (hl₁ ▸ S_in.capEmpty : BallFilling (fun _ => Unit) ℓ₁).Isotopic
          (hl₂ ▸ (hj.symm ▸ G_in.geometry) : BallFilling (fun _ => Unit) ℓ₁) := by
      rintro _ rfl _ rfl _; exact hS_in
    exact this (eF S_out.inputIndex) heF (S_out.filling.link S_out.inputIndex)
      S_out.input.symm hlink_F
  have hG_in_unit : (heF.symm ▸ G_in.geometry :
      BallFilling (fun _ => Unit) (G_out.geometry.link (eF S_out.inputIndex))).IsInUnitBall := by
    have : ∀ (j : Fin G_out.geometry.n) (hj : j = i₀),
        (hj.symm ▸ G_in.geometry :
          BallFilling (fun _ => Unit) (G_out.geometry.link j)).IsInUnitBall := by
      rintro _ rfl; exact hG_in.mapLabels (fun _ _ => ())
    exact this _ heF
  have hS_in_unit : (S_out.input.symm ▸ S_in.capEmpty :
      BallFilling (fun _ => Unit) (S_out.filling.link S_out.inputIndex)).IsInUnitBall := by
    have : ∀ (ℓ' : FramedLink) (heq : G_out.link i₀ = ℓ'),
        (heq ▸ S_in.capEmpty : BallFilling (fun _ => Unit) ℓ').IsInUnitBall := by
      rintro _ rfl; exact S_in.capEmpty_isInUnitBall
    exact this _ S_out.input.symm
  have hraw_iso : (SphericalCobordism.rawCompCapEmpty S_in S_out).Isotopic G_res.geometry :=
    Filling.IsSubst.isotopic_congr hF_along S_out.inputIndex hS_in_unit hG_in_unit
      hlink_F hG_in_cast_iso (SphericalCobordism.rawCompCapEmpty_isSubst S_in S_out) hs_geom'
  have hcap_iso : (S_in.comp S_out).capEmpty.Isotopic S_res.capEmpty :=
    ((SphericalCobordism.capEmpty_comp_isotopic_rawCompCapEmpty S_in S_out).trans hraw_iso).trans
      hS_res.symm
  have hfill_iso : (S_in.comp S_out).filling.Isotopic S_res.filling :=
    (SphericalCobordism.capEmpty_isotopic_iff_filling_isotopic _ _).mp hcap_iso
  have hfinal := LinearMap.congr_fun (F.filling_isotopic hfill_iso)
    ((T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass)
  exact (oneInputEval_eq T G_out hnF).trans
    ((congrArg (T.cobordismMap S_out) hv.symm).trans
      (hcomp.symm.trans (hfinal.trans (nullaryEval_eq T F.emptyDiagram G_res hnRes).symm)))

include F in
/-- **Law 5b — Signed grafting law (`1 → 1`)** (MWW Theorem 5.2; F l.207–210, 1287–1302):
substituting a one-input unit-ball filling `G_in` into a one-input filling `G_out` agrees
with evaluating `G_in` into the input slot of `G_out` via `SphericalCobordism.comp`. -/
theorem oneInputEval_signedSubst_oneInput {ℓ : FramedLink}
    (G_out : BallFilling T.linkHomology ℓ) (hnF : G_out.n = 1) (i : Fin G_out.n)
    (G_in : BallFilling T.linkHomology (G_out.link i)) (hnG : G_in.n = 1)
    (G_res : BallFilling T.linkHomology ℓ) (hnRes : G_res.n = 1) {ε : ℤˣ}
    (hG_in : G_in.IsInUnitBall) (hsubst : G_out.SignedSubst T.linkGrade i G_in G_res ε)
    (hval : oneInputEval T G_in hnG = G_out.label i) :
    oneInputEval T G_out hnF = ((ε : ℤ) : k) • oneInputEval T G_res hnRes := by
  revert G_in hnG G_res hnRes ε hG_in hsubst hval
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
  rw [hi]
  intro G_in hnG G_res hnRes ε hG_in hsubst hval
  obtain ⟨rfl, hs⟩ := hsubst.sign_eq_one_of_le_one hnF (by omega)
  let i₀ : Fin G_out.n := ⟨0, by omega⟩
  obtain ⟨eS, hs_along⟩ := hs
  let j₀ : Fin G_in.n := ⟨0, by omega⟩
  let k₀ : Fin G_res.n := ⟨0, by omega⟩
  have heS : eS.symm (.inr j₀) = k₀ := Fin.ext (by have := (eS.symm (.inr j₀)).isLt; omega)
  have htag : G_res.tag k₀ = G_in.tag j₀ := heS ▸ (hs_along.2.1 j₀).1
  have hlink : G_res.geometry.link k₀ = G_in.geometry.link j₀ := congrArg Sigma.fst htag
  have hlabel_heq : HEq (G_res.label k₀) (G_in.label j₀) := (Sigma.ext_iff.mp htag).2
  simp only [Units.val_one, Int.cast_one, one_smul]
  have hv := (oneInputEval_eq T G_in hnG).symm.trans hval
  let S_out := ClosedDiskMovies.oneInputExterior G_out.geometry hnF
  let S_in := ClosedDiskMovies.oneInputExterior G_in.geometry hnG
  let S_res := ClosedDiskMovies.oneInputExterior G_res.geometry hnRes
  have hcomp := LinearMap.congr_fun (F.comp_map S_in S_out) (G_in.label j₀)
  change T.cobordismMap (S_in.comp S_out) (G_in.label j₀) =
    T.cobordismMap S_out (T.cobordismMap S_in (G_in.label j₀)) at hcomp
  have hS_out : S_out.filling.Isotopic G_out.geometry :=
    (SphericalCobordism.presentsBall_radial_iff G_out.geometry hnF S_out).mp
      (ClosedDiskMovies.oneInputExterior_presents G_out.geometry hnF)
  have hS_in : S_in.filling.Isotopic G_in.geometry :=
    (SphericalCobordism.presentsBall_radial_iff G_in.geometry hnG S_in).mp
      (ClosedDiskMovies.oneInputExterior_presents G_in.geometry hnG)
  have hS_res : S_res.filling.Isotopic G_res.geometry :=
    (SphericalCobordism.presentsBall_radial_iff G_res.geometry hnRes S_res).mp
      (ClosedDiskMovies.oneInputExterior_presents G_res.geometry hnRes)
  obtain ⟨Φ, eF, hF_along⟩ := hS_out
  have heF : eF S_out.inputIndex = i₀ :=
    Fin.ext (by have hgn : G_out.geometry.n = 1 := hnF; have := (eF S_out.inputIndex).isLt; omega)
  have hs_geom : G_out.geometry.IsSubst i₀ G_in.geometry G_res.geometry :=
    ⟨eS, hs_along.mapLabels (fun _ _ => ())⟩
  have hs_geom' : G_out.geometry.IsSubst (eF S_out.inputIndex)
      (heF.symm ▸ G_in.geometry) G_res.geometry := by
    have : ∀ (j : Fin G_out.geometry.n) (hj : j = i₀),
        G_out.geometry.IsSubst j (hj.symm ▸ G_in.geometry) G_res.geometry := by
      rintro _ rfl; exact hs_geom
    exact this _ heF
  have hlink_F : G_out.geometry.link (eF S_out.inputIndex) = S_out.filling.link S_out.inputIndex :=
    congrArg Sigma.fst (hF_along.2.1 S_out.inputIndex)
  have hG_in_cast_iso : (S_out.input.symm ▸ S_in.filling :
        BallFilling (fun _ => Unit) (S_out.filling.link S_out.inputIndex)).Isotopic
      (hlink_F ▸ (heF.symm ▸ G_in.geometry)) := by
    have : ∀ (j : Fin G_out.geometry.n) (hj : j = i₀)
        (ℓ₁ : FramedLink) (hl₁ : G_out.geometry.link i₀ = ℓ₁)
        (hl₂ : G_out.geometry.link j = ℓ₁),
        (hl₁ ▸ S_in.filling : BallFilling (fun _ => Unit) ℓ₁).Isotopic
          (hl₂ ▸ (hj.symm ▸ G_in.geometry) : BallFilling (fun _ => Unit) ℓ₁) := by
      rintro _ rfl _ rfl _; exact hS_in
    exact this (eF S_out.inputIndex) heF (S_out.filling.link S_out.inputIndex)
      S_out.input.symm hlink_F
  have hG_in_unit : (heF.symm ▸ G_in.geometry :
      BallFilling (fun _ => Unit) (G_out.geometry.link (eF S_out.inputIndex))).IsInUnitBall := by
    have : ∀ (j : Fin G_out.geometry.n) (hj : j = i₀),
        (hj.symm ▸ G_in.geometry :
          BallFilling (fun _ => Unit) (G_out.geometry.link j)).IsInUnitBall := by
      rintro _ rfl; exact hG_in.mapLabels (fun _ _ => ())
    exact this _ heF
  have hS_in_unit : (S_out.input.symm ▸ S_in.filling :
      BallFilling (fun _ => Unit) (S_out.filling.link S_out.inputIndex)).IsInUnitBall := by
    have : ∀ (ℓ' : FramedLink) (heq : G_out.link i₀ = ℓ'),
        (heq ▸ S_in.filling : BallFilling (fun _ => Unit) ℓ').IsInUnitBall := by
      rintro _ rfl; exact S_in.inUnitBall
    exact this _ S_out.input.symm
  have hraw_iso : (SphericalCobordism.rawComp S_in S_out).Isotopic G_res.geometry :=
    Filling.IsSubst.isotopic_congr hF_along S_out.inputIndex hS_in_unit hG_in_unit
      hlink_F hG_in_cast_iso
      ((SphericalCobordism.rawComp_isOrderedSubst S_in S_out).imp fun _ h => h.2) hs_geom'
  have hfill_base : (S_in.comp S_out).filling.Isotopic S_res.filling :=
    ((SphericalCobordism.comp_filling_isotopic_rawComp S_in S_out).trans hraw_iso).trans hS_res.symm
  have haux : ∀ (ℓ₁ ℓ₂ : FramedLink) (hl : ℓ₂ = ℓ₁)
      (S₁ : SphericalCobordism ℓ₁ ℓ) (S₂ : SphericalCobordism ℓ₂ ℓ)
      (w₁ : T.linkHomology ℓ₁) (w₂ : T.linkHomology ℓ₂),
      S₁.filling.Isotopic S₂.filling → HEq w₂ w₁ →
      T.cobordismMap S₁ w₁ = T.cobordismMap S₂ w₂ := by
    rintro _ _ rfl S₁ S₂ w₁ w₂ hiso hw
    rw [eq_of_heq hw, F.filling_isotopic hiso]
  exact (oneInputEval_eq T G_out hnF).trans
    ((congrArg (T.cobordismMap S_out) hv.symm).trans
      (hcomp.symm.trans
        ((haux _ _ hlink (S_in.comp S_out) S_res (G_in.label j₀) (G_res.label k₀)
          hfill_base hlabel_heq).trans (oneInputEval_eq T G_res hnRes).symm)))

end SphericalFunctoriality

end ExoticS4
