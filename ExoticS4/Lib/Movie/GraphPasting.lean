/-
Relative graph pasting in an actual ambient filling (F l.601-605, 709-713).
-/
module

public import ExoticS4.Lib.Movie.GraphRounding
public import ExoticS4.Lib.Movie.Motion
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend

/-!
# Model graph comparisons inside a framed filling

Extend the vertical model motion along an open framed chart. The same motion
reads both sides of the cut, preserves the actual filling's full defining map
and carrier, and is stationary on every input ball that misses its support.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Metric TauCeti Topology
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- F l.601-605, 709-713: perform a graph bend or change of rounded profile by
a compactly supported motion in a common framed chart of the actual filling.
The sheet stays fixed as a set with its complete defining map. Input ball
charts are stationary on the closed unit ball when the supporting chart
region misses them, and the dependent labels are retained. -/
theorem exists_actualGraphPasting (F : Filling H X o c)
    (χ : (E2 × ℝ) × ℝ → X) (hχ : IsLocalDiffeomorph 𝓘(ℝ, (E2 × ℝ) × ℝ) (𝓡 4) ∞ χ)
    (hopen : IsOpenEmbedding χ)
    (hchart : ∀ z, (χ z ∈ F.surface.carrier ↔ z.1.1 = 0) ∧ F.surface.f (χ z) = z.1.1)
    (f g : E2 × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A : Set (E2 × ℝ)} (hA : IsCompact A) (heq : EqOn f g Aᶜ)
    {U : Set ((E2 × ℝ) × ℝ)} (hU : IsOpen U)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ A, (z, f z + t * (g z - f z)) ∈ U)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (χ '' U)) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ χ '' U → Φ (t, y) = y) ∧
      (∀ t : unitInterval, ∀ z, Φ (t, χ (z, f z)) = χ (z, f z + (t : ℝ) * (g z - f z))) ∧
      (∀ z, ∃ w, Φ.final (χ z) = χ w ∧ w.1 = z.1 ∧
        (g w.1 ≤ w.2 ↔ f z.1 ≤ z.2) ∧ (w.2 ≤ g w.1 ↔ z.2 ≤ f z.1)) ∧
      (∀ z, (F.surface.f (Φ.final (χ z)) = F.surface.f (χ z)) ∧
        (Φ.final (χ z) ∈ F.surface.carrier ↔ χ z ∈ F.surface.carrier)) ∧
      F.Isotopic (move F Φ) ∧ (move F Φ).surface = F.surface ∧
      (∀ i, (move F Φ).tag i = F.tag i) ∧
      ∀ i y, y ∈ closedBall (0 : E4) 1 → (move F Φ).chart i y = F.chart i y := by
  obtain ⟨Λ, K, hK, hKU, hΛ, hbase, hgraphs⟩ :=
    exists_supportedGraphInterpolation f g hf hg hA heq hU htrack
  obtain ⟨Φ, hΦ, hfix⟩ := Diffeotopy.exists_extend_of_isCompact hχ hopen Λ hK hΛ
  have hfixU : ∀ t y, y ∉ χ '' U → Φ (t, y) = y :=
    fun t y hy => hfix t y fun hyK => hy (image_mono hKU hyK)
  have hchartMove z : (F.surface.f (Φ.final (χ z)) = F.surface.f (χ z)) ∧
      (Φ.final (χ z) ∈ F.surface.carrier ↔ χ z ∈ F.surface.carrier) := by
    rw [Diffeotopy.final_apply, hΦ]
    exact ⟨(hchart (Λ (1, z))).2.trans
      ((congrArg Prod.fst (hbase 1 z)).trans (hchart z).2.symm),
      (by simpa only [hbase 1 z] using (hchart (Λ (1, z))).1 : _ ↔ z.1.1 = 0).trans
        (hchart z).1.symm⟩
  have hall y : (F.surface.f (Φ.final y) = F.surface.f y) ∧
      (Φ.final y ∈ F.surface.carrier ↔ y ∈ F.surface.carrier) := by
    by_cases hy : y ∈ range χ
    · obtain ⟨z, rfl⟩ := hy
      exact hchartMove z
    · have hstay := hfixU 1 y (fun h => hy (image_subset_range χ U h))
      simp [Diffeotopy.final_apply, hstay]
  have hcarrier : Φ.final '' F.surface.carrier = F.surface.carrier :=
    Set.ext fun y => ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hall x).2.mpr hx,
      fun hy => ⟨Φ.final.symm y, (hall _).2.mp ((Φ.final.apply_symm_apply y).symm ▸ hy),
        Φ.final.apply_symm_apply y⟩⟩
  have hnormal : F.surface.f ∘ Φ.final.toEquiv.symm = F.surface.f :=
    funext fun y => ((hall (Φ.final.symm y)).1).symm.trans
      (congrArg F.surface.f (Φ.final.apply_symm_apply y))
  have hsurface : (move F Φ).surface = F.surface := congrArg₂ SurfaceData.mk hcarrier hnormal
  have hfinal z : Λ.final (z, f z) = (z, g z) := by
    rw [Diffeotopy.final_apply, hgraphs, Set.Icc.coe_one, one_mul, add_comm (f z), sub_add_cancel]
  refine ⟨Φ, hfixU, fun t z => (hΦ t (z, f z)).trans (congrArg χ (hgraphs t z)),
    fun z => ⟨Λ.final z, by simpa only [Diffeotopy.final_apply] using hΦ 1 z,
      by simpa only [Diffeotopy.final_apply] using hbase 1 z,
      graphSides_of_ambientInterpolation Λ f g hbase hfinal z⟩,
    hchartMove, isotopic_move F Φ, hsurface, move_tag F Φ, fun i y hy => ?_⟩
  change Φ.final (F.chart i y) = F.chart i y
  rw [Diffeotopy.final_apply]
  exact hfixU 1 _ (Set.disjoint_left.mp (hballs i) (mem_image_of_mem _ hy))

/-- F l.599-605, 665-690: two motions with disjoint supports commute at
every time, so the two orders give identical actual fillings with their
original ball indices and dependent labels. -/
theorem move_disjointPastes (F : Filling H X o c) (Φ Ψ : Diffeotopy (𝓡 4) ∞ X)
    {A B : Set X} (hAB : Disjoint A B)
    (hΦ : ∀ t x, x ∉ A → Φ (t, x) = x) (hΨ : ∀ t x, x ∉ B → Ψ (t, x) = x) :
    move (move F Φ) Ψ = move (move F Ψ) Φ := by
  have retain (P : Diffeotopy (𝓡 4) ∞ X) (C : Set X)
      (hP : ∀ t x, x ∉ C → P (t, x) = x) (t : unitInterval) (x : X) (hx : x ∈ C) :
      P (t, x) ∈ C := by
    by_contra hn
    have hsame : P.timeSlice t (P (t, x)) = P.timeSlice t x := by
      rw [Diffeotopy.timeSlice_apply, Diffeotopy.timeSlice_apply, hP _ _ hn]
    exact hn (((P.timeSlice t).injective hsame).symm ▸ hx)
  have hcomm : Φ.trans Ψ = Ψ.trans Φ := by
    apply Diffeotopy.ext
    rintro ⟨t, x⟩
    rw [Diffeotopy.trans_apply, Diffeotopy.trans_apply]
    by_cases hx : x ∈ A
    · rw [hΨ t x (Set.disjoint_left.mp hAB hx),
        hΨ t (Φ (t, x)) (Set.disjoint_left.mp hAB (retain Φ A hΦ t x hx))]
    · by_cases hy : x ∈ B
      · rw [hΦ t x hx, hΦ t (Ψ (t, x))
          (Set.disjoint_right.mp hAB (retain Ψ B hΨ t x hy))]
      · rw [hΦ t x hx, hΨ t x hy, hΦ t x hx]
  rw [move_move, move_move, hcomm]

end ExoticS4.Movie
