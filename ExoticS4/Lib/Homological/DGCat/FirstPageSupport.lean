module

public import ExoticS4.Lib.Homological.DGCat.BarLengthPage

/-!
# A supporting first length page of the total ground-field bar

A denominator killing the leading internal cohomology class removes the top
length of a finite representative (F l.3019–3021, 3039–3048).
-/

public section

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- If the exterior actions on total and internal layer cohomology are induced
by the same length-preserving chain lifts, every prime supporting the total
bar supports some first length page. The denominator varies with the class. -/
theorem exists_firstPage_of_mem_bar_support
    {A : Type*} [CommRing A] [Module A (barTensor M L).H] [∀ n, Module A (barLayer M L n).H]
    (p : PrimeSpectrum A) (hp : p ∈ Module.support A (barTensor M L).H)
    (lift : A → (barTensor M L).V →ₗ[k] (barTensor M L).V)
    (hLength : ∀ s, PreservesLengthLinear M L (lift s))
    (hComm : ∀ s x, lift s ((barTensor M L).d x) = (barTensor M L).d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hPage : ∀ s n ξ, barPageOneMap M L (lift s) (hLength s) (hComm s) n ξ = s • ξ) :
    ∃ n, p ∈ Module.support A (barLayer M L n).H := by
  by_contra! h
  apply bar_notMem_support_of_second_page M L p ?_ hp
  rintro n _ ⟨⟨x, hz⟩, hx, rfl⟩
  let η := (barPageOneTop M L n x hx hz).val
  obtain ⟨s, hs, hkill⟩ := (Module.notMem_support_iff'.mp (h n)) η
  have hx' := hLength s n x hx
  have hz' := GComplex.map_closed_of_comm (lift s) (hComm s) hz
  have htop : (barLayer M L n).cls _ (barLayerProj_closed M L n hx' hz') = 0 := by
    exact (GComplex.cls_congr _ _ _ (barLayerProj_mapLinear M L (lift s) (hLength s) n hx)).trans
      ((hPage s n η).trans hkill)
  obtain ⟨u, hu⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp htop
  exact ⟨s, hs, lift s x, hz', (GComplex.mapTotalH_cls (lift s) (hComm s) x hz).symm.trans
    (hTotal s _), hx', 0, u, map_zero _, by rw [map_zero, zero_add, hu]⟩

end ExoticS4.DGCat
