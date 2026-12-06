/-
Finite-length convergence for the tested relative remainder tower (X l.253–258, 8148–8152).
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarLength
public import ExoticS4.Lib.Homological.DGCat.LeftBarCone
public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit
public import ExoticS4.Lib.Homological.Filtration

/-!
# Convergence of the relative remainder tower

A map that is null-homotopic on each coefficient complex lowers the ordinary
bar-length filtration on cohomology. A class therefore dies after finitely
many remainder steps. This uses finite support of the ordinary bar.
-/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [CommRing k] {C D : DGCat k}

private theorem barMap_preserves_length (M : C.RightModule) {L L' : C.LeftModule}
    (f : L.Hom L') (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n) :
    (barMap M f).f x ∈ barLength M L' n := by
  refine barLength_le M L n ((barLength M L' n).comap (barMap M f).f) (fun s hs y => ?_) hx
  change barMapV false M (fun a => (f.app a).f) (barLayerIncl M L s y) ∈ barLength M L' n
  rw [barMapV_incl]
  exact barLayerIncl_mem_length M L' hs _

private theorem barMap_layerProj (M : C.RightModule) {L L' : C.LeftModule}
    (f : L.Hom L') (n : ℕ) (x : (barTensor M L).V) :
    barLayerProj M L' n ((barMap M f).f x) =
      mapLayer false M (fun a => (f.app a).f) n (barLayerProj M L n x) := by
  suffices he : barLayerProj M L' n ∘ₗ (barMap M f).f =
      mapLayer false M (fun a => (f.app a).f) n ∘ₗ barLayerProj M L n from
    LinearMap.congr_fun he x
  refine barTensor_ext fun s y => ?_
  change barLayerProj M L' n (barMapV false M (fun a => (f.app a).f) (barLayerIncl M L s y)) =
    mapLayer false M (fun a => (f.app a).f) n (barLayerProj M L n (barLayerIncl M L s y))
  rw [barMapV_incl]
  rcases eq_or_ne s n with rfl | hs
  · simp only [barLayerProj_incl]
  · simp only [barLayerProj_incl_ne M L hs, barLayerProj_incl_ne M L' hs, map_zero]

/-- A coefficientwise null-homotopic map lowers the bar-length filtration on
cohomology, even if the homotopies need not preserve the module action (X l.253–258). -/
theorem barMapH_lowers_of_nullhomotopy (M : C.RightModule) {L L' : C.LeftModule}
    (f : L.Hom L') (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hg : ∀ c x, (L'.obj c).d (g c x) + g c ((L.obj c).d x) = (f.app c).f x)
    (n : ℕ) {ξ : (barTensor M L).H} (hξ : ξ ∈ barLengthH M L n) :
    (barMap M f).mapH ξ ∈ barLengthBelowH M L' n := by
  obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
  change x ∈ barLength M L n at hx
  let w := (barMap M f).f x
  have hw := barMap_preserves_length M f n hx
  have hclosed := (barMap M f).map_closed hz
  let y := mapLayer true M g n (barLayerProj M L n x)
  have hy : (barLayer M L' n).d y = barLayerProj M L' n w := by
    rw [barMap_layerProj]
    have he := mapLayer_d true M g (fun c => (f.app c).f)
      (fun c z => by simpa only [sg_true, neg_smul, one_smul, sub_neg_eq_add] using hg c z)
      n (barLayerProj M L n x)
    have htop := barLayerProj_closed M L n hx hz
    rw [htop, map_zero] at he
    simpa only [sg_true, smul_zero, sub_zero, Bool.not_true] using he
  exact ⟨⟨w - (barTensor M L').d (barLayerIncl M L' n y),
      barCorrect_closed M L' hclosed n y⟩,
    barCorrect_mem M L' n hw y hy,
    (GComplex.cls_eq_of_sub_eq_d _ hclosed (barCorrect_closed M L' hclosed n y)
      (barLayerIncl M L' n y) (by abel)).symm.trans ((barMap M f).mapH_cls x hz).symm⟩

/-- A step of the tested relative remainder tower lowers ordinary bar length
on cohomology (X l.253–258, 8148–8152). -/
theorem DGFunctor.relativeRemainderStep_lowers (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule)
    (i n : ℕ) {ξ : (barTensor M (F.relativeRemainder L i)).H}
    (hξ : ξ ∈ barLengthH M (F.relativeRemainder L i) n) :
    (barMap M (F.relativeRemainderStep L i)).mapH ξ ∈
      barLengthBelowH M (F.relativeRemainder L (i + 1)) n := by
  have hh (d : D.Obj) :
      ∃ g : ((F.relativeRemainder L i).obj d).V →ₗ[k]
          ((F.relativeRemainder L (i + 1)).obj d).V,
        ∀ x, ((F.relativeRemainder L (i + 1)).obj d).d (g x) +
          g (((F.relativeRemainder L i).obj d).d x) =
            ((F.relativeRemainderStep L i).app d).f x := by
    obtain ⟨c, rfl⟩ := hsurj d
    exact F.relativeRemainderStep_contract L i c
  choose g hg using hh
  exact barMapH_lowers_of_nullhomotopy M (F.relativeRemainderStep L i) g hg n hξ

/-- A tested class killed by a remainder step comes from the tested induced term
(F l.3022–3026, X l.8148–8152). -/
theorem DGFunctor.exists_mapH_eq_of_relativeRemainderStep {K : Type} [Field K]
    {A B : DGCat K} (F : DGFunctor A B) (M : B.RightModule) (L : B.LeftModule) (i : ℕ)
    {ξ : (barTensor M (F.relativeRemainder L i)).H}
    (hξ : (barMap M (F.relativeRemainderStep L i)).mapH ξ = 0) :
    ∃ η, (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η = ξ := by
  let φ := F.relativeAug (F.relativeRemainder L i)
  let f := barMap M φ
  let p := leftBarCone M φ
  let ι := GComplex.coneIncl f
  have hcomp : ∀ x, (p.comp ι).f x = (barMap M (F.relativeRemainderStep L i)).f x := by
    intro x
    change barConeJ M φ 0 + barConeI M φ x = _
    rw [map_zero, zero_add]
    rfl
  refine GComplex.exists_mapH_eq_of_coneIncl f ((leftBarCone_quasiIso M φ).1 ?_)
  rw [map_zero, ← GComplex.Hom.mapH_comp]
  exact (GComplex.Hom.mapH_congr hcomp ξ).trans hξ

/-- Compose the specified tested remainder maps over a finite interval. -/
noncomputable def DGFunctor.relativeRemainderTrans (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) (i : ℕ) :
    (r : ℕ) → GComplex.Hom (barTensor M (F.relativeRemainder L i))
      (barTensor M (F.relativeRemainder L (i + r)))
  | 0 => GComplex.Hom.id _
  | r + 1 => (barMap M (F.relativeRemainderStep L (i + r))).comp
    (F.relativeRemainderTrans M L i r)

private theorem remainderTrans_length (F : DGFunctor C D) (hsurj : Function.Surjective F.obj)
    (M : D.RightModule) (L : D.LeftModule) (i : ℕ)
    {ξ : (barTensor M (F.relativeRemainder L i)).H} :
    ∀ r n, ξ ∈ barLengthH M (F.relativeRemainder L i) (r + n) →
      (F.relativeRemainderTrans M L i r).mapH ξ ∈
        barLengthH M (F.relativeRemainder L (i + r)) n := by
  intro r
  induction r with
  | zero =>
    intro n hξ
    change (GComplex.Hom.id _).mapH ξ ∈ barLengthH M (F.relativeRemainder L i) n
    simpa only [GComplex.Hom.mapH_id, Nat.zero_add] using hξ
  | succ r ih =>
    intro n hξ
    have h := ih (n + 1) (by simpa only [Nat.succ_add, Nat.add_succ] using hξ)
    change ((barMap M (F.relativeRemainderStep L (i + r))).comp
      (F.relativeRemainderTrans M L i r)).mapH ξ ∈
        barLengthH M (F.relativeRemainder L (i + r + 1)) n
    rw [GComplex.Hom.mapH_comp]
    simpa only [barLengthBelowH_succ] using
      F.relativeRemainderStep_lowers hsurj M L (i + r) (n + 1) h

/-- Every tested remainder class dies at a finite later stage (X l.253–258).
The number of steps can be bounded by one plus the ordinary bar length of a
cycle representing the class. -/
theorem DGFunctor.relativeRemainderTrans_eventually_zero (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule)
    (i : ℕ) (ξ : (barTensor M (F.relativeRemainder L i)).H) :
    ∃ r : ℕ, (F.relativeRemainderTrans M L i r).mapH ξ = 0 := by
  obtain ⟨n, hn⟩ := barLengthH_exhaustive M (F.relativeRemainder L i) ξ
  have h := remainderTrans_length F hsurj M L i n 0 (Nat.add_zero n ▸ hn)
  have hz := F.relativeRemainderStep_lowers hsurj M L (i + n) 0 h
  refine ⟨n + 1, ?_⟩
  simpa only [DGFunctor.relativeRemainderTrans, GComplex.Hom.mapH_comp, barLengthBelowH_zero,
    Submodule.mem_bot] using hz

end ExoticS4.DGCat
