/-
The diagonal lower bound after a strict change of rings (X l.3803–3811).
-/
module

public import ExoticS4.Lib.Homological.DGCat.LeftBarCone
public import ExoticS4.Lib.Homological.DGCat.RelativeBarConvergence
public import ExoticS4.Lib.Homological.DGCat.RelativeRemainderBound
public import ExoticS4.Lib.Homological.Filtration

/-!
# Relative bounds pass to the target

Each normalized induced term tests in the original lower bound. Exactness
makes every tested remainder step injective below that bound. A tested
class eventually dies in the remainder tower, so a class in low degree
must already vanish.
-/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [Field k] {C D : DGCat k}

private theorem testedRemainderStep_injective (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) (i : ℕ) {d e : ℤ}
    (h : (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).CohGE d)
    (he : e < d) (ξ : (barTensor M (F.relativeRemainder L i)).H)
    (hξ : ξ ∈ (barTensor M (F.relativeRemainder L i)).Hδ e)
    (hz : (barMap M (F.relativeRemainderStep L i)).mapH ξ = 0) : ξ = 0 := by
  let φ := F.relativeAug (F.relativeRemainder L i)
  let f := barMap M φ
  let p := leftBarCone M φ
  let ι := GComplex.coneIncl f
  have hcomp : ∀ x, (p.comp ι).f x = (barMap M (F.relativeRemainderStep L i)).f x := by
    intro x
    change barConeJ M φ 0 + barConeI M φ x = _
    rw [map_zero, zero_add]
    rfl
  have hz' : ι.mapH ξ = 0 := by
    apply (leftBarCone_quasiIso M φ).1
    rw [map_zero, ← GComplex.Hom.mapH_comp]
    exact (GComplex.Hom.mapH_congr hcomp ξ).trans hz
  obtain ⟨η, hη⟩ := GComplex.exists_mapH_eq_of_coneIncl f hz'
  obtain ⟨η', hη', hηeq⟩ := f.exists_mem_Hδ_of_mapH_mem (hη.symm ▸ hξ)
  rw [h e he, Submodule.mem_bot] at hη'
  exact hη.symm.trans (hηeq.symm.trans (by rw [hη', map_zero]))

/-- A tested left module of relative bound `d` retains that bound across a
strict change of rings (X l.3803–3811). -/
theorem LeftModule.hasRelativeBound_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) (L : D.LeftModule) (d : ℤ)
    (hL : (F.restrictLeft L).HasRelativeBound d) : L.HasRelativeBound d := by
  intro M hM
  have hR : ∀ i, (F.restrictLeft (F.relativeRemainder L i)).HasRelativeBound d := by
    intro i
    induction i with
    | zero => exact hL
    | succ i ih => exact F.relativeRemainder_hasRelativeBound hF _ ih
  have hP i : (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).CohGE d :=
    (F.derivedChangeOfRings_cohGE_iff M (F.restrictLeft (F.relativeRemainder L i)) d).2
      (hR i (F.restrictRight M) (fun c => hM (F.obj c)))
  intro e he
  apply eq_bot_iff.2
  intro ξ hξ
  apply (Submodule.mem_bot k).2
  change ξ ∈ (barTensor M (F.relativeRemainder L 0)).Hδ e at hξ
  obtain ⟨r, hr⟩ := F.relativeRemainderTrans_eventually_zero hsurj M L 0 ξ
  have hinj : ∀ s, (F.relativeRemainderTrans M L 0 s).mapH ξ = 0 → ξ = 0 := by
    intro s
    induction s with
    | zero =>
      intro h0
      change (GComplex.Hom.id _).mapH ξ = 0 at h0
      simpa only [GComplex.Hom.mapH_id] using h0
    | succ s ih =>
      intro hz
      have hz' := (GComplex.Hom.mapH_comp (barMap M (F.relativeRemainderStep L (0 + s)))
        (F.relativeRemainderTrans M L 0 s) ξ).symm.trans hz
      exact ih (testedRemainderStep_injective F M L (0 + s) (hP (0 + s)) he _
        ((F.relativeRemainderTrans M L 0 s).mapH_mem_Hδ hξ) hz')
  exact hinj r hr

end ExoticS4.DGCat
