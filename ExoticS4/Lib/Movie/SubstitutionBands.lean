/-
Common regular bands for actual substitutions (F l.601, 700–713).
-/
module

public import ExoticS4.Lib.Movie.ActualCutBands
public import ExoticS4.Lib.Movie.SubstitutionTransport

/-!
# A common regular band on both sides of a substitution

One ambient motion retains the same actual substitution. After picking a regular
band for the original moved filling, the substitution is confined off that band.
The unchanged complete framing germ gives the same joint differential for the
resulting filling.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {F F' : Filling H X o c} {i : Fin F.n}
  {G : BallFilling H (F.link i)}
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [Nontrivial N]

/-- F l.601, 700–713: near any prescribed normal value, one ambient motion
and one nearby parallel cut produce a common band of positive width for an
actual substitution. All levels in the band are ambient regular, transverse
to both actual sheets and disjoint from all original and inserted closed balls.
The two fillings have equal complete framed germs along the band. -/
theorem exists_isSubst_move_regularCutNeighborhood (h : F.IsSubst i G F')
    (hG : G.IsInUnitBall) (normal : X → N) (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    (a : N) {r : ℝ} (hr : 0 < r) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      F.Isotopic (move F Φ) ∧ F'.Isotopic (move F' Φ) ∧
      (move F Φ).IsSubst i G (move F' Φ) ∧
      ∃ b ∈ ball a r, ∃ ε > 0,
        let band := normal ⁻¹' closedBall b ε
        (∀ t ∈ closedBall b ε, IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal t) ∧
        (∀ j, Disjoint ((move F Φ).chart j '' closedBall (0 : E4) 1) band) ∧
        (∀ j, Disjoint ((move F' Φ).chart j '' closedBall (0 : E4) 1) band) ∧
        ((move F Φ).surface.restrictRegion band).SameGerm
          ((move F' Φ).surface.restrictRegion band) ∧
        (∀ x ∈ (move F Φ).surface.carrier, x ∈ band →
          Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F Φ).surface.f x).prod
            (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x))) ∧
        (∀ x ∈ (move F' Φ).surface.carrier, x ∈ band →
          Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F' Φ).surface.f x).prod
            (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x))) := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E4 X
  obtain ⟨a₀, ha₀reg, ha₀⟩ := (hn.dense_isRegularValue (by simp)).exists_mem_open
    isOpen_ball ⟨a, mem_ball_self hr⟩
  obtain ⟨Φ, hF, hF', hs, hclear₀, _, _⟩ := exists_isSubst_move_balls_avoiding h hG
    (isClosed_singleton.preimage hn.continuous) (dense_compl_regular_fiber normal a₀ ha₀reg)
  let P := move F Φ
  let Q := move F' Φ
  have ha₀clear : a₀ ∉ normal '' closedInputRegion P := by
    rintro ⟨x, hx, hxa⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hclear₀ j) hj hxa
  obtain ⟨C, b, hb, ε, hε, hreg⟩ := exists_regularCutNeighborhood_of_clear P normal hn
    ha₀reg ha₀clear isOpen_ball ha₀
  let := C.chartedSpace
  let band := normal ⁻¹' closedBall b ε
  have hclear (j : Fin P.n) : Disjoint (P.chart j '' closedBall (0 : E4) 1) band :=
    Set.disjoint_left.mpr fun x hx hxb => (hreg (normal x) hxb).2.2
      ⟨x, mem_iUnion.mpr ⟨j, hx⟩, rfl⟩
  have hgerm := hs.sameGerm_restrictRegion (hclear i)
  have ht x (hx : x ∈ P.surface.carrier) (hxb : x ∈ band) :
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) P.surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x)) := by
    let y : C.sheet.carrier := ⟨x, C.cover hx, P.isFramedSurface.f_eq_zero x hx⟩
    exact (C.isRegularPoint_normal_iff normal hn y).mp
      ((hreg (normal x) hxb).2.1.isRegularPoint (show normal (y : X) = normal x from rfl))
  refine ⟨Φ, hF, hF', hs, b, hb, ε, hε, fun t ht => (hreg t ht).1,
    hclear, hs.balls_disjoint hG hclear, hgerm, ht, ?_⟩
  intro x hx hxb
  have hxP : x ∈ (P.surface.restrictRegion band).carrier := hgerm.1.symm ▸ ⟨hx, hxb⟩
  exact hgerm.mfderiv_eq hxP ▸ ht x hxP.1 hxb

end ExoticS4.Movie
