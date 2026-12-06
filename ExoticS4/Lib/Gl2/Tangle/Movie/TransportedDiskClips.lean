module

public import ExoticS4.Lib.Gl2.Tangle.Movie.DiskMotion
public import ExoticS4.Lib.Gl2.Tangle.Movie.TransportedFillingLee
public import ExoticS4.Lib.Movie.TimeSubdivision
public import ExoticS4.Lib.Movie.CutLiftTransport

/-!
# Transported labelled fillings across disk clips

F l.1302–1306, 1313–1354. The filling at a cut is the actual ambient image
of the original framed and labelled filling. Successive-time motion takes
this filling to the next cut exactly. Signed roundings on each clip supply
Lee squares, which paste on the common reading at each cut.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff

namespace ExoticS4.Movie

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

private theorem move_eq_of_final (F : Filling H X o c)
    {Φ Ψ : TauCeti.Diffeotopy (𝓡 4) ∞ X} (h : Φ.final = Ψ.final) :
    move F Φ = move F Ψ := by
  simp only [move, h]

/-- Carry the whole filling to a chosen time, preserving the ball labels and
the full framed germ (F l.1302–1306). -/
def fillingAt (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (t : unitInterval) : Filling H X o c :=
  move F (timeIncrement Φ 0 t)

@[simp] theorem fillingAt_zero (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    fillingAt F Φ 0 = F :=
  (move_eq_of_final F (by simp [timeIncrement_final])).trans (move_refl F)

@[simp] theorem fillingAt_one (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    fillingAt F Φ 1 = move F Φ :=
  move_eq_of_final F ((by simp [timeIncrement_final] :
    (timeIncrement Φ 0 1).final = Φ.timeSlice 1).trans Φ.final_def.symm)

/-- The exact filling at the next cut is the image of the previous one under
the corresponding increment of the very same ambient motion. -/
theorem move_fillingAt_increment (F : Filling H X o c)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a b : unitInterval) :
    move (fillingAt F Φ a) (timeIncrement Φ a b) = fillingAt F Φ b :=
  (move_move F _ _).trans (move_eq_of_final F (by
    simp [TauCeti.Diffeotopy.final_trans, timeIncrement_final, ← Diffeomorph.trans_assoc]))

/-- Every clip transports the input enumeration in order, with sign one.
The label spaces here may come from any signed lasagna algebra (F l.203–207,
1302–1306). -/
theorem fillingAt_signed_increment {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    (F : Filling A.H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a b : unitInterval) :
    (fillingAt F Φ a).SignedIsotopy A.grade (fillingAt F Φ b) 1 := by
  rw [← move_fillingAt_increment F Φ a b]
  exact signedIsotopy_move A _ _

/-- A finite time subdivision coming from a local admissibility condition
retains the actual filling and label transport on every successive clip. -/
theorem exists_filling_subdivision (F : Filling H X o c)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) {U : Set (unitInterval × unitInterval)}
    (hU : IsOpen U) (diag : ∀ t, (t, t) ∈ U) :
    ∃ (N : ℕ) (τ : ℕ → unitInterval), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      ∀ n < N, (∀ u ∈ Set.Icc (τ n) (τ (n + 1)), (τ n, u) ∈ U) ∧
        move (fillingAt F Φ (τ n)) (timeIncrement Φ (τ n) (τ (n + 1))) =
          fillingAt F Φ (τ (n + 1)) := by
  obtain ⟨N, τ, hN, h0, hmono, h1, hclips⟩ := exists_time_subdivision hU diag
  exact ⟨N, τ, hN, h0, hmono, h1, fun n _ =>
    ⟨hclips n, move_fillingAt_increment F Φ (τ n) (τ (n + 1))⟩⟩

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

/-- Compare a clip's two composites using #605 on the actual successive
images of one labelled filling. Each composite has its own rounded reading
in the signed evaluator (F l.1302–1306, 1351–1354). -/
theorem LeeSquare.of_rounded_clip {D₀ D₁ D₀' D₁' : Diagram P k E}
    {left : DiskMotionReading Event D₀ D₁} {right : DiskMotionReading Event D₀' D₁'}
    {atStart : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex}
    {atEnd : Lee[φ].obj D₁.complex ⟶ Lee[φ].obj D₁'.complex}
    (evaluator : SignedBallEvaluator S (Lee[φ].obj D₀.complex) (Lee[φ].obj D₁'.complex))
    (atlas : BallMovieAtlas B) (F : Filling H X o c)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a b : unitInterval) {m n : S.Presentation}
    (hm : S.represents m (fillingAt F Φ a)) (hn : S.represents n (fillingAt F Φ b))
    (roundedLeft : Cx.Homotopic (Lee[φ].map (left.equiv readEvent).hom ≫ atEnd) (evaluator.read m))
    (roundedRight :
      Cx.Homotopic (atStart ≫ Lee[φ].map (right.equiv readEvent).hom) (evaluator.read n)) :
    LeeSquare readEvent φ left right atStart atEnd := by
  refine roundedLeft.trans ((evaluator.read_homotopic_of_move atlas (fillingAt F Φ a)
    (timeIncrement Φ a b) hm ?_).trans roundedRight.symm)
  simpa only [move_fillingAt_increment] using hn

/-- Concatenate the first `n` signed clips, retaining the actual presentation
at each cut (F l.1313–1327). -/
def clipComposite (D : ℕ → Diagram P k E)
    (clips : ∀ i, DiskMotionReading Event (D i) (D (i + 1))) :
    (n : ℕ) → DiskMotionReading Event (D 0) (D n)
  | 0 => .recut (.identity (D 0))
  | n + 1 => (clipComposite D clips n).then (clips n)

/-- Clip comparisons paste into the whole square when both sides use one
reading of the labelled filling at each common cut (F l.1302–1306, 1351–1354). -/
theorem LeeSquare.clipComposite {D D' : ℕ → Diagram P k E}
    {left : ∀ i, DiskMotionReading Event (D i) (D (i + 1))}
    {right : ∀ i, DiskMotionReading Event (D' i) (D' (i + 1))}
    (filling : ∀ i, Lee[φ].obj (D i).complex ⟶ Lee[φ].obj (D' i).complex)
    (n : ℕ) (clips : ∀ i < n, LeeSquare readEvent φ (left i) (right i)
      (filling i) (filling (i + 1))) :
    LeeSquare readEvent φ (DiskMotionReading.clipComposite D left n)
      (DiskMotionReading.clipComposite D' right n) (filling 0) (filling n) := by
  induction n with
  | zero =>
    change Cx.Homotopic (Lee[φ].map (𝟙 _) ≫ filling 0) (filling 0 ≫ Lee[φ].map (𝟙 _))
    exact Cx.Homotopic.of_eq <|
      ((congrArg (· ≫ filling 0) (Lee[φ].map_id (D 0).complex)).trans
        (Category.id_comp _)).trans
        (((congrArg (filling 0 ≫ ·) (Lee[φ].map_id (D' 0).complex)).trans
          (Category.comp_id _)).symm)
  | succ n ih =>
    change LeeSquare readEvent φ ((DiskMotionReading.clipComposite D left n).then (left n))
      ((DiskMotionReading.clipComposite D' right n).then (right n)) (filling 0) (filling (n + 1))
    exact LeeSquare.then readEvent φ (ih (fun i hi => clips i (Nat.lt_succ_of_lt hi)))
      (clips n (Nat.lt_succ_self n))

end ExoticS4.Gl2.Tangle.DiskMotionReading
