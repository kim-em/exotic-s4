module

public import ExoticS4.Lib.Gl2.Tangle.Movie.TransportedDiskClips
public import ExoticS4.Lib.Movie.SignedBallFragment

/-!
# Compare a disk clip using a finite signed fragment

Compare the two independently supplied rounded presentations using signed
recuts into the local fragment and back out at its real endpoint fillings
(F l.587–605, 1302–1306, 1351–1354).
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff

namespace ExoticS4.Movie

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The shell clock gives exactly the actual time-slice filling of a disk
motion (F l.589–598, 1302–1306). -/
theorem shellFilling_eq_fillingAt (F : Filling H X o c)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (s : ℝ) :
    shellFilling F Φ s =
      fillingAt F Φ
        ⟨TauCeti.collaredSmoothTransition s, TauCeti.collaredSmoothTransition_mem s⟩ := by
  simp [shellFilling, fillingAt, move, timeIncrement_final]

end ExoticS4.Movie

namespace ExoticS4.Gl2.Tangle.DiskMotionReading

open CategoryTheory ExoticS4.Movie

universe w

variable {k R RLee : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  [CommRing RLee] [Algebra k RLee] [Invertible (2 : RLee)] {P : Pigments R}
  {E : Type} {Event : {E' : Type} → Diagram P k E' → Diagram P k E' → Type*}
  (readEvent : ∀ {E' : Type} {D D' : Diagram P k E'},
    Event D D' → Cx.HEquiv D.complex D'.complex)
  (φ : R →ₐ[k] RLee)

local notation "Lee[" φ "]" => Cx.map (FoamCat.readSpecialization P φ)

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
  {ι : Type w} {B : ι → BallReadingContext S}

/-- Use the prescribed signed local fragment, with its own endpoint recuts,
to compare the actual two rounded composites of a clip
(F l.587–605, 1302–1306, 1351–1354). -/
theorem LeeSquare.of_signed_fragment {D₀ D₁ D₀' D₁' : Diagram P k E}
    {left : DiskMotionReading Event D₀ D₁} {right : DiskMotionReading Event D₀' D₁'}
    {atStart : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex}
    {atEnd : Lee[φ].obj D₁.complex ⟶ Lee[φ].obj D₁'.complex}
    (evaluate : S.Presentation → (Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₁'.complex))
    (atlas : SignedBallAtlas B evaluate) (F : Filling H X o c)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a b : unitInterval) {m n p q : S.Presentation}
    (hm : S.represents m (fillingAt F Φ a)) (hn : S.represents n (fillingAt F Φ b))
    (hp : S.represents p (fillingAt F Φ a)) (hq : S.represents q (fillingAt F Φ b))
    (fragment : Relation.EqvGen (S.signedMoves evaluate).step p q)
    (roundedLeft : Cx.Homotopic (Lee[φ].map (left.equiv readEvent).hom ≫ atEnd) (evaluate m))
    (roundedRight : Cx.Homotopic (atStart ≫ Lee[φ].map (right.equiv readEvent).hom) (evaluate n)) :
    LeeSquare readEvent φ left right atStart atEnd :=
  let e := move_fillingAt_increment F Φ a b
  let joined := atlas.compare_motion_readings (Φ := timeIncrement Φ a b)
    hm (e.symm ▸ hn) hp (e.symm ▸ hq) fragment
  roundedLeft.trans (((S.signedEvaluator evaluate).read_homotopic_of_moves joined).trans
    roundedRight.symm)

/-- A classified finite shell cover supplies the fragment of a disk clip.
The endpoint presentations describe the same labelled fillings as the
collared clock, so signed recuts can attach either rounded reading
(F l.589–605, 1302–1306). -/
theorem LeeSquare.of_signed_shell {D₀ D₁ D₀' D₁' : Diagram P k E}
    {left : DiskMotionReading Event D₀ D₁} {right : DiskMotionReading Event D₀' D₁'}
    {atStart : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex}
    {atEnd : Lee[φ].obj D₁.complex ⟶ Lee[φ].obj D₁'.complex}
    (evaluate : S.Presentation → (Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₁'.complex))
    (atlas : SignedBallAtlas B evaluate) (F : Filling H X o c)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) {M : Type} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] {flag : FlagFamily M} {catalogue : FlagModelCatalogue}
    (shell : DecoratedShellReading (S.signedMoves evaluate) flag catalogue (shellFilling F Φ))
    {s t : ℝ} (cover : FiniteModelCoverOn catalogue flag s t) {m n : S.Presentation}
    (hm : S.represents m (shellFilling F Φ s)) (hn : S.represents n (shellFilling F Φ t))
    (roundedLeft : Cx.Homotopic (Lee[φ].map (left.equiv readEvent).hom ≫ atEnd) (evaluate m))
    (roundedRight : Cx.Homotopic (atStart ≫ Lee[φ].map (right.equiv readEvent).hom) (evaluate n)) :
    LeeSquare readEvent φ left right atStart atEnd :=
  let es := shellFilling_eq_fillingAt F Φ s
  let et := shellFilling_eq_fillingAt F Φ t
  LeeSquare.of_signed_fragment readEvent φ evaluate atlas F Φ _ _
    (es ▸ hm) (et ▸ hn)
    (es ▸ shell.read_represents s cover.left_nonexceptional)
    (et ▸ shell.read_represents t cover.right_nonexceptional)
    (shell.compare cover) roundedLeft roundedRight

end ExoticS4.Gl2.Tangle.DiskMotionReading
