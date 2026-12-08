import ExoticS4.Paper.Manifold.SatelliteSectorMarkedCollar
import ExoticS4.Paper.Manifold.SatelliteStrictSelfLegs

/-!
# Disjoint annular neighborhoods of the three satellite cuffs

The full logarithmic sector stays in the middle part of the opened cylinder on either
side. Its radius therefore misses the inner wall of that half; the opposite inner wall
lies strictly beyond the separating chord. The original signed collar and both native
self collars thus give three pairwise disjoint open annuli at every rounding time
(X l.652–656, 864–883).
-/

open Metric Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding

/-- The native axial coordinate on the full closed logarithmic bank is strictly between
minus and plus two thirds. In particular it never reaches either inner bank. -/
theorem logarithmicCylinder_height_bound (b : Bool) {x : ℝ × ℝ} (hx : ‖x‖ ≤ 6/5) :
    |(logarithmicCylinder b x).2.val| < 2/3 := by
  have hr := sectorMap_norm_bounds hx
  have hn : ‖sectorMap x‖ = Real.exp (reach*x.2) := by
    rw [sectorMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hn] at hr
  rw [logarithmicCylinder_height, abs_lt]
  have hd : 0 < Real.exp (reach*x.2) + 1 := by positivity
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith [hr.1]), (div_lt_iff₀ hd).mpr (by linarith [hr.2])⟩

private theorem other_wall {b : Bool} (z : ℂ) (hz : inHalf b z) (w : Circle) :
    z ≠ center (!b)+(w:ℂ)/4 := by
  rintro rfl
  have hr := abs_le.mp ((Complex.abs_re_le_norm (w:ℂ)).trans_eq (Circle.norm_coe w))
  cases b <;> norm_num [inHalf,EndPantsAnnuli.center,Complex.div_ofNat_re] at hz <;> linarith

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- Even the closed exterior sector band avoids both complete physical self-collar targets. -/
theorem closedSectorBand_ne_selfCollar (b c : Bool) (v : SectorRim) (r : SectorDepth)
    (w : Circle) (t : InnerHeight) :
    closedSectorBand p hp n b (v,r) ≠ selfCollar p hp n c (w,t) := by
  intro he
  let x := r.val • v.val
  let q := logarithmicCylinder b x
  let u := (openRimParam q.2).val.1
  have hn : ‖x‖ ≤ 6/5 := by
    change ‖r.val • v.val‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by linarith [r.property.1])]
    simpa using r.property.2
  have hu : u ≠ 0 := by
    intro h
    have h' := (openRimParam_inner q.2).mp h
    have hb := logarithmicCylinder_height_bound b hn
    change |q.2.val| < 2/3 at hb
    linarith
  have hmodel : ((placementHomeomorph p hp n).symm (closedSectorBand p hp n b (v,r))).val.1.val =
      (halfAnnulus b (q.1,u)).val.val := by
    change ((placementHomeomorph p hp n).symm ((placementHomeomorph p hp n) _)).val.1.val = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  rw [he, (selfCollar_coordinates p hp n c w t).1] at hmodel
  by_cases hc : c = b
  · subst c
    apply hu ((halfAnnulus_on_inner b q.1 u).mp ?_)
    rw [← hmodel,add_sub_cancel_left]
    simp
  · have hh : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact other_wall _ (halfAnnulus b (q.1,u)).property w hmodel.symm

/-- The whole rounded external collar target misses each physical self collar. -/
theorem roundedSectorCollar_disjoint_selfCollar (s : I) (b : Bool) :
    Disjoint (roundedSectorCollar p hp n s).target (selfCollar p hp n b).target := by
  apply disjoint_left.mpr
  intro z he hi
  rcases hval : (roundedSectorCollar p hp n s).symm z with ⟨w,t⟩
  rcases hval' : (selfCollar p hp n b).symm z with ⟨w',t'⟩
  have h₀ := (roundedSectorCollar p hp n s).right_inv he
  have h₁ := (selfCollar p hp n b).right_inv hi
  rw [hval] at h₀
  rw [hval'] at h₁
  obtain ⟨c,v,r,h⟩ := roundedSectorCollar_on_bank p hp n s w t
  apply closedSectorBand_ne_selfCollar p hp n c b v r w' t'
  apply (physicalAmbient p hp n s).injective
  rw [← h,h₀,ambient_selfCollar,h₁]

/-- The two inner cuff collars and the external one, in the order of the genus-two marking. -/
def threeCollars (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) :
    Fin 3 → OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  ![realSelfCollar p hp n false _ (hk false), realSelfCollar p hp n true _ (hk true),
    roundedSectorCollar p hp n s]

@[simp] theorem threeCollars_source (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) :
    (threeCollars p hp n s k hk e).source = univ := by
  fin_cases e <;> simp [threeCollars]

/-- The three physical targets are pairwise disjoint for arbitrary positive self-collar
speeds, winding, and rounding time. -/
theorem threeCollars_disjoint (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) :
    Pairwise fun i j ↦ Disjoint (threeCollars p hp n s k hk i).target (threeCollars p hp n s k hk j).target := by
  have hi := selfCollars_disjoint p hp n
  have he := roundedSectorCollar_disjoint_selfCollar p hp n s
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | simpa [threeCollars, realSelfCollar_target, selfCollar_target] using hi
    | simpa [threeCollars, realSelfCollar_target, selfCollar_target] using hi.symm
    | simpa [threeCollars, realSelfCollar_target, selfCollar_target] using he false
    | simpa [threeCollars, realSelfCollar_target, selfCollar_target] using (he false).symm
    | simpa [threeCollars, realSelfCollar_target, selfCollar_target] using he true
    | simpa [threeCollars, realSelfCollar_target, selfCollar_target] using (he true).symm

/-- The two original middle meridians followed by the rounded, based external perimeter. -/
def threeCuffs (s : I) : Fin 3 → C(Circle,boundaryFaces p hp) :=
  ![strandMeridian p hp n false, strandMeridian p hp n true,
    (physicalAmbient p hp n s).toContinuousMap.comp (perimeter p hp n).toCircle]

theorem threeCollars_zero (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) (w : Circle) :
    threeCollars p hp n s k hk e (w,0) = threeCuffs p hp n s e w := by
  fin_cases e
  · exact realSelfCollar_zero p hp n false _ _ w
  · exact realSelfCollar_zero p hp n true _ _ w
  · exact Subtype.ext (roundedSectorCollar_zero p hp n s w)

/-- All three specified parametrizations embed closed circles in the physical boundary. -/
theorem threeCuffs_embedding (s : I) (e : Fin 3) : IsClosedEmbedding (threeCuffs p hp n s e) := by
  apply (threeCuffs p hp n s e).continuous.isClosedEmbedding
  intro u v h
  let k := fun _ : Bool ↦ (1:ℝ)
  have hk : ∀ b, 0 < k b := fun _ ↦ zero_lt_one
  rw [← threeCollars_zero p hp n s k hk, ← threeCollars_zero p hp n s k hk] at h
  exact congrArg Prod.fst ((threeCollars p hp n s k hk e).injOn (by simp) (by simp) h)

/-- The three parametrized central circles have disjoint ranges. -/
theorem threeCuffs_disjoint (s : I) :
    Pairwise fun i j ↦ Disjoint (range (threeCuffs p hp n s i)) (range (threeCuffs p hp n s j)) := by
  let k := fun _ : Bool ↦ (1:ℝ)
  have hk : ∀ b, 0 < k b := fun _ ↦ zero_lt_one
  have hsub (e : Fin 3) : range (threeCuffs p hp n s e) ⊆ (threeCollars p hp n s k hk e).target := by
    rintro _ ⟨w,rfl⟩
    rw [← threeCollars_zero p hp n s k hk]
    exact (threeCollars p hp n s k hk e).map_source (by simp)
  intro i j hij
  exact (threeCollars_disjoint p hp n s k hk hij).mono (hsub i) (hsub j)

/-- The two actual pants cover exactly the complement of the three indexed central circles. -/
theorem roundedCharts_complement_threeCuffs (s : I) :
    (roundedChart p hp n s false).source ∪ (roundedChart p hp n s true).source =
      (⋃ e, range (threeCuffs p hp n s e))ᶜ := by
  rw [roundedCharts_cover]
  congr 1
  ext x
  simp only [mem_union,mem_preimage,mem_iUnion,mem_range]
  constructor
  · rintro ((⟨w,hw⟩|⟨w,rfl⟩)|⟨w,rfl⟩)
    · exact ⟨2,w,Subtype.ext hw⟩
    · exact ⟨0,w,rfl⟩
    · exact ⟨1,w,rfl⟩
  · rintro ⟨e,w,rfl⟩
    fin_cases e
    · exact Or.inl (Or.inr ⟨w,rfl⟩)
    · exact Or.inr ⟨w,rfl⟩
    · exact Or.inl (Or.inl ⟨w,rfl⟩)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
