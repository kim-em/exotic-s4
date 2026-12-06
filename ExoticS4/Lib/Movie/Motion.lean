/-
Actual filling transport for supported geometric comparisons (F l.587-601).
-/
module

public import ExoticS4.Lib.Lasagna.Map
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation

/-!
# Ambient motions of actual fillings

The motion, dependent labels, chart germs and full surface germ are retained together.
On a closed ambient manifold `Movie.move` supplies the actual intermediate fillings
needed by finite fragmentation; the condition at infinity is vacuous.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter
open scoped Manifold ContDiff Topology

section General

variable {X : Type} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) X (Fin 4)}
  {c : SurfaceData X}

/-- A specified ambient motion realizes exactly the existing filling-isotopy relation.
Keeping the motion explicit allows imposing support conditions below. -/
def RealizesMotion (F G : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (e : Fin F.n ≃ Fin G.n) : Prop :=
  (∃ K : Set X, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
    (∀ i, G.tag (e i) = F.tag i) ∧
    (∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), G.chart (e i) y = Φ.final (F.chart i y)) ∧
    G.surface.carrier = Φ.final '' F.surface.carrier ∧
    ∀ᶠ x in 𝓝ˢ F.surface.carrier, G.surface.f (Φ.final x) = F.surface.f x

/-- One geometric comparison supported inside an oriented ball chart. The labels and
framed germs are transported by the same ambient motion, not discarded. -/
def BallSupportedChange (F G : Filling H X o c) : Prop :=
  ∃ β : E4 → X, IsBallChart o β ∧
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (e : Fin F.n ≃ Fin G.n),
      RealizesMotion F G Φ e ∧
        ∀ t, ∀ x ∉ β '' ball (0 : E4) 1, Φ (t, x) = x

/-- Forget only the recorded choice of ambient motion. -/
theorem RealizesMotion.isotopic {F G : Filling H X o c}
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) : F.Isotopic G := ⟨Φ, e, h⟩

end General

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- F l.596-601: the actual image filling under an ambient motion. Its link and label
are read in the transported chart, so neither needs a new choice or identification. -/
def move (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) : Filling H X o c :=
  F.map Φ.final (Φ.isOrientationPreservingAt_final (by simp) o)
    (SurfaceData.isMapOf_of_compact c Φ.final.toEquiv c)

@[simp] theorem move_n (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    (move F Φ).n = F.n := rfl

@[simp] theorem move_chart (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (i : Fin F.n) (y : E4) : (move F Φ).chart i y = Φ.final (F.chart i y) := rfl

@[simp] theorem move_tag (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (i : Fin F.n) : (move F Φ).tag i = F.tag i := rfl

/-- F l.596-601: the transported filling realizes precisely its chosen motion. -/
theorem realizesMotion_move (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    RealizesMotion F (move F Φ) Φ (Equiv.refl _) := by
  refine ⟨⟨univ, isCompact_univ, fun _ _ hx => (hx (mem_univ _)).elim⟩,
    fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl, rfl, ?_⟩
  exact Eventually.of_forall fun x => congrArg F.surface.f (Φ.final.symm_apply_apply x)

/-- Every intermediate image is isotopic to the original filling (F l.596-601). -/
theorem isotopic_move (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    F.Isotopic (move F Φ) := (realizesMotion_move F Φ).isotopic

/-- A factor supported in the specified chart gives an actual geometric comparison. -/
theorem ballSupportedChange_move (F : Filling H X o c) {β : E4 → X}
    (hβ : IsBallChart o β) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (hΦ : ∀ t, ∀ x ∉ β '' ball (0 : E4) 1, Φ (t, x) = x) :
    BallSupportedChange F (move F Φ) :=
  ⟨β, hβ, Φ, Equiv.refl _, realizesMotion_move F Φ, hΦ⟩

/-- F l.596-601: the remaining discrepancy after exact ambient transport is stationary.
It consists precisely of the allowed chart germs, dependent tags and surface germ. -/
theorem RealizesMotion.from_move {F G : Filling H X o c}
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) :
    RealizesMotion (move F Φ) G (TauCeti.Diffeotopy.refl (𝓡 4) ∞ X) e := by
  refine ⟨⟨univ, isCompact_univ, fun _ _ hx => (hx (mem_univ _)).elim⟩,
    h.2.1, ?_, ?_, ?_⟩
  all_goals simp only [TauCeti.Diffeotopy.final_refl, Diffeomorph.coe_refl, id_eq, Set.image_id]
  · exact h.2.2.1
  · exact h.2.2.2.1
  · have hf := eventually_nhdsSet_image_symm Φ.final.toHomeomorph h.2.2.2.2
    simpa [move, SurfaceData.map] using hf

/-- F l.596-601: pointwise composition of motions agrees with successive image fillings. -/
theorem move_move (F : Filling H X o c) (Φ Ψ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    move (move F Φ) Ψ = move F (Φ.trans Ψ) := by
  cases F
  simp [move, Filling.map, SurfaceData.map, Set.image_image, Function.comp_def]

/-- The identity ambient motion gives the original filling. -/
@[simp] theorem move_refl (F : Filling H X o c) :
    move F (TauCeti.Diffeotopy.refl (𝓡 4) ∞ X) = F := by
  simp [move, Filling.map, SurfaceData.map]

/-- On a closed manifold realization depends on the endpoint, since every motion
has compact support in the ambient manifold. This does not compare paths of placements. -/
theorem RealizesMotion.of_final_eq {F G : Filling H X o c}
    {Φ Ψ : TauCeti.Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) (hfinal : Φ.final = Ψ.final) : RealizesMotion F G Ψ e :=
  ⟨⟨univ, isCompact_univ, fun _ _ hx => (hx (mem_univ _)).elim⟩, hfinal ▸ h.2⟩

/-- A stationary reindexing and framed-germ change is supported in any supplied ball.
The data outside the defining germs were never part of the isotopy relation. -/
theorem ballSupportedChange_of_stationary {F G : Filling H X o c} {β : E4 → X}
    (hβ : IsBallChart o β) {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G (TauCeti.Diffeotopy.refl (𝓡 4) ∞ X) e) :
    BallSupportedChange F G :=
  ⟨β, hβ, TauCeti.Diffeotopy.refl (𝓡 4) ∞ X, e, h,
    fun t x _ => TauCeti.Diffeotopy.refl_apply (t, x)⟩

end ExoticS4.Movie
