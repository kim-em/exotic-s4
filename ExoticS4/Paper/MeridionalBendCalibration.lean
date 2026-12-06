module

public import ExoticS4.Spikes.MarkedBendSign
public import ExoticS4.Lib.Lasagna.Puncture

/-!
# Calibrating a rounded meridional movie

In F 1294–1302 the input to bending is an open movie with a disk class and
a specified rounded ball. The latter can be evaluated before choosing a bend.
The signed prescription on a spanning family determines both bends. On the
positive core the remaining normalization can be detected by idempotence of
a single closed stationary movie (X 1752–1765).
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedMeridionalCut

open DGCat
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (G : DerivedGluingTheory k) {m : ℕ} (a b : Matching m)

local notation "D" => G.gl2.disk m
local notation "w" => G.gl2.web

/-- Open movie classes and their specified rounded, labelled balls. The open
classes must span the disk Hom (F 1294–1302). Neither reading uses a bend. -/
structure RoundedMovies where
  /-- The open movies to be read in both boundary conventions (F 1294–1302). -/
  Movie : Type
  /-- The open matching Hom class before rounding (F 1294–1302). -/
  disk : Movie → ((D).Hom (w a) (w b)).H
  /-- The labelled ball obtained by rounding this movie (F 1294–1302). -/
  ball : Movie → BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a b)
  span_disk : Submodule.span k (Set.range disk) = ⊤

variable {G a b} (M : RoundedMovies G a b)

/-- The identification of the forward bend on the chosen movie generators
with their signed exterior evaluations (F 1294–1302). -/
def RoundedMovies.Reads (bend : ((D).Hom (w a) (w b)).H →ₗ[k]
    G.marking.evaluator.signed.linkHomology (G.marking.evaluator.round a b)) : Prop :=
  ∀ i, bend (M.disk i) = G.marking.evaluator.toClosedDiskMovies.op (M.ball i).geometry
    (⨂ₜ[k] j, G.marking.label _ ((M.ball i).label j))

/-- Evaluating the same geometric balls fixes the bend on every disk class
(F 1294–1302). -/
theorem RoundedMovies.reads_unique {f g} (hf : M.Reads f) (hg : M.Reads g) : f = g :=
  LinearMap.ext_on_range M.span_disk fun i => (hf i).trans (hg i).symm

/-- Both directions of the marked bend recover the independent readings of
each specified movie, including the bend around the turned bank (F 1296–1302). -/
theorem RoundedMovies.snake_readings (h : M.Reads (G.marking.evaluator.bend a b).toLinearMap)
    (i : M.Movie) :
    unbend G a b (Skein.mk (M.ball i)) = M.disk i ∧
    G.marking.evaluator.turnedBend a b (((G.disks.turn m).map (w a) (w b)).mapH (M.disk i)) =
      G.marking.label _ (G.lasagna.algebra.ev (M.ball i)) :=
  ⟨(G.marking.evaluator.bend a b).injective ((unbend_mk G a b _).trans (h i).symm),
    (G.marking.evaluator.turn_eq a b _).trans ((h i).trans (G.marking.ball_eq _).symm)⟩

open CategoryTheory in
/-- Read the rounded exterior by its cap. Applying the cup recovers its ball
evaluation by the triangle identities of the supplied movie adjunction.
The coordinates identify the two movie Homs independently (F 1296–1302). -/
theorem RoundedMovies.reads_of_snake
    {Closed Open : Type*} [Category Closed] [Category Open]
    {L : Closed ⥤ Open} {R : Open ⥤ Closed} (adj : L ⊣ R) (vac : Closed) (web : Open)
    (openCoord : ((D).Hom (w a) (w b)).H ≃ (L.obj vac ⟶ web))
    (closedCoord : G.marking.evaluator.signed.linkHomology (G.marking.evaluator.round a b) ≃
      (vac ⟶ R.obj web))
    (cup : ∀ i, closedCoord (G.marking.evaluator.bend a b (M.disk i)) =
      adj.unit.app vac ≫ R.map (openCoord (M.disk i)))
    (cap : ∀ i, L.map (closedCoord (G.marking.label _ (G.lasagna.algebra.ev (M.ball i)))) ≫
      adj.counit.app web = openCoord (M.disk i)) :
    M.Reads (G.marking.evaluator.bend a b).toLinearMap :=
  fun i => (closedCoord.injective ((cup i).trans
    ((congrArg (adj.homEquiv vac web) (cap i).symm).trans
      ((adj.homEquiv vac web).apply_symm_apply _)))).trans (G.marking.ball_eq _)

/-- A signed geometric marking refines the raw evaluator by identifying its
bend with ball evaluation on independently presented open movies (F 1294–1302). -/
structure GeometricBendMarking (G : DerivedGluingTheory k) where
  /-- Independent open and rounded readings at each ordered pair of matchings (F 1294–1302). -/
  movies : ∀ {n} (s t : Matching n), RoundedMovies G s t
  reads : ∀ {n} (s t : Matching n), (movies s t).Reads (G.marking.evaluator.bend s t).toLinearMap

/-- With the rounded movies fixed the opposite sign fails even on the
endomorphisms of one matching (F 1296–1302). -/
theorem GeometricBendMarking.opposite_fails [CharZero k] (K : GeometricBendMarking G)
    (a : Matching m) :
    ¬ (K.movies a a).Reads (-(G.marking.evaluator.bend a a).toLinearMap) := by
  intro h
  let f := G.marking.evaluator.bend a a
  let u := (D).cohomologyCategory.id (w a)
  have hu : f u ≠ 0 := (map_ne_zero_iff f f.injective).mpr (matching_id_ne_zero G a)
  have he : -f u = f u :=
    LinearMap.congr_fun ((K.movies a a).reads_unique h (K.reads a a)) u
  exact hu ((smul_eq_zero.mp ((two_smul k (f u)).trans (neg_eq_iff_add_eq_zero.mp he))).resolve_left
    two_ne_zero)

/-- In the two-foot disk there is only the specified one-arc matching
(X 1752–1765). -/
theorem eq_oneArc (a : Matching 1) : a = Matching.oneArc :=
  (show a.σ = Matching.oneArc.σ → a = Matching.oneArc from fun h => by cases a; congr) <|
    Equiv.ext fun i => (show ∀ i j : Fin 2, j ≠ i → j = Matching.oneArc.σ i from by decide)
      i (a.σ i) (a.noFix i)

section OneCore

local notation "arc" => Matching.oneArc
local notation "d" => DGCat.id (DGCat.cohomologyCategory (G.gl2.disk 1)) (G.gl2.web arc)
variable {A : AnnularTheory k} (C : AnnularComparison G.gl2 A)
local notation "V" => A.core [true]
local notation "e" => A.Ann.cohomologyCategory.id V
local notation "close" => closeBall G C (P := [true]) (Q := [true]) rfl rfl arc
local notation "mul" => A.Ann.cohomologyCategory.compL V V V

private theorem close_eq (x : Rounded G arc arc) :
    close x = (C.closure [true] [true] 1 rfl rfl (G.gl2.web arc)).mapH (unbend G arc arc x) :=
  (GComplex.Hom.mapH_comp _ _ _).symm

/-- C9 spanning puts the annular unit in the scalar line of the closure of
the *specified* disk unit (X 1758–1765). -/
theorem core_unit_multiple (u : Rounded G arc arc) (hu : unbend G arc arc u = d) :
    ∃ c : k, c • close u = e := by
  let H := ((G.gl2.disk 1).Hom (G.gl2.web arc) (G.gl2.web arc)).Hdeg 0 0
  let cl := C.closure [true] [true] 1 rfl rfl (G.gl2.web arc)
  have hmem : e ∈ H.map cl.mapH :=
    (iSup_le (fun a => by rw [eq_oneArc a]; exact le_rfl)).trans'
      (C.closure_span [true] [true] 1 rfl rfl 0)
      (A.Ann.cohomologyCategory.id_deg V)
  obtain ⟨v, hv, he⟩ := hmem
  obtain ⟨c, hc⟩ := scalar_of_identity_ball G arc u hu ((unbend G arc arc).symm v)
    (by rw [LinearEquiv.apply_symm_apply]; exact hv)
  exact ⟨c, ((close).map_smul c u).symm.trans ((congrArg close hc).trans
    ((close_eq C _).trans ((congrArg cl.mapH ((unbend G arc arc).apply_symm_apply v)).trans he)))⟩

/-- A single idempotence check normalizes the closure without assuming an
annular unit equation or rescaling the comparison (X 1758–1765). -/
theorem core_identity_iff_idempotent (u : Rounded G arc arc) (hu : unbend G arc arc u = d) :
    close u = e ↔ mul (close u) (close u) = close u := by
  obtain ⟨c, hc⟩ := core_unit_multiple C u hu
  exact ⟨fun h => h ▸ A.Ann.cohomologyCategory.id_compL V V e, fun h =>
    (A.Ann.cohomologyCategory.id_compL V V (close u)).symm.trans
      ((congrArg (fun t => mul t (close u)) hc.symm).trans
        ((LinearMap.congr_fun ((mul).map_smul c (close u)) (close u)).trans
          ((congrArg (c • ·) h).trans hc)))⟩

/-- Removing two marked copies of the stationary filling from its surface
produces the two-hole exterior. Placing the same filling in both holes
recovers it in the ordinary skein module, before applying either bend or C9
(F 1299–1302, X 1758–1760). -/
theorem double_puncture (B : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round arc arc))
    (left right : Filling.DiskChart B B)
    (disj : Disjoint (left.place '' Metric.closedBall 0 1) (right.place '' Metric.closedBall 0 1)) :
    let v := G.lasagna.algebra.ev B
    let ext := (left.after right disj v).puncture v
    let i : Fin (B.n + 2) := 0
    let j : Fin (B.n + 2) := (0 : Fin (B.n + 1)).succ
    sewBalls G arc ext i j (Fin.succ_ne_zero _).symm rfl rfl (Skein.mk B) (Skein.mk B) =
      Skein.mk B := by
  let v := G.lasagna.algebra.ev B
  let ext := (left.after right disj v).puncture v
  have h := ((left.after right disj v).mk_puncture (A := G.lasagna.algebra)).trans right.mk_puncture
  change Skein.mk ((ext.updateLabel (0 : Fin (B.n + 2))
    (Skein.ballEval _ _ (Skein.mk B))).updateLabel
    (0 : Fin (B.n + 1)).succ (Skein.ballEval _ _ (Skein.mk B))) = _
  rw [Skein.ballEval_mk, Skein.ballEval_mk]
  exact (show Skein.mk (A := G.lasagna.algebra) _ = Skein.mk ext from
    congrArg Skein.mk (show (ext.updateLabel _ (ext.label (0 : Fin (B.n + 2)))).updateLabel
      (0 : Fin (B.n + 1)).succ (ext.label (0 : Fin (B.n + 1)).succ) = ext by
        simp only [Filling.updateLabel, Function.update_eq_self])).trans h

/-- A stationary open movie and the placements of its two rounded copies
in the output cylinder. These fields concern only the open disk reading,
the framed carriers and the normal germs (F 1294–1302, X 1758–1760). -/
structure StationaryCore (K : GeometricBendMarking G) where
  /-- The chosen stationary movie on the positive matching (X 1752–1760). -/
  movie : (K.movies arc arc).Movie
  stationary : (K.movies arc arc).disk movie = d
  /-- The chart for the outer factor in ordered stacking (X 1758–1760). -/
  left : Filling.DiskChart ((K.movies arc arc).ball movie) ((K.movies arc arc).ball movie)
  /-- The chart for the inner factor in ordered stacking (X 1758–1760). -/
  right : Filling.DiskChart ((K.movies arc arc).ball movie) ((K.movies arc arc).ball movie)
  disjoint : Disjoint (left.place '' Metric.closedBall 0 1) (right.place '' Metric.closedBall 0 1)

variable {K : GeometricBendMarking G} (S : StationaryCore K)

/-- The specified rounded stationary cylinder of F 1294–1302. -/
abbrev StationaryCore.ball := (K.movies arc arc).ball S.movie

/-- Its independent disk reading calibrates the rounded filling (F 1294–1302). -/
theorem StationaryCore.disk_unit : unbend G arc arc (Skein.mk S.ball) = d :=
  (((K.movies arc arc).snake_readings (K.reads arc arc) S.movie).1).trans S.stationary

/-- Ordinary signed sewing in the actual twice-punctured exterior of the
stationary cylinder (F 1299–1302). -/
def StationaryCore.sew :=
  let v := G.lasagna.algebra.ev S.ball
  let ext := (S.left.after S.right S.disjoint v).puncture v
  sewBalls G arc ext (0 : Fin (S.ball.n + 2)) (0 : Fin (S.ball.n + 1)).succ
    (Fin.succ_ne_zero _).symm rfl rfl

/-- Two disk identities fill the two holes with positive coefficient (X 1758–1760). -/
theorem StationaryCore.sew_unit : S.sew (Skein.mk S.ball) (Skein.mk S.ball) = Skein.mk S.ball :=
  double_puncture S.ball S.left S.right S.disjoint

/-- Comparing the one physical double insertion with annular stacking is
equivalent to calibrating the specified annular identity and preserving
multiplication on the whole disk scalar line (X 1758–1765, F 1294–1302).
No annular unit normalization is assumed. -/
theorem StationaryCore.double_insertion_iff :
    let u := Skein.mk S.ball
    let H := ((G.gl2.disk 1).Hom (G.gl2.web arc) (G.gl2.web arc)).Hdeg 0 0
    close (S.sew u u) = mul (close u) (close u) ↔
      close u = e ∧ ∀ x y, unbend G arc arc x ∈ H → unbend G arc arc y ∈ H →
        close (S.sew y x) = mul (close y) (close x) := by
  dsimp only
  constructor
  · intro h
    have ha := (core_identity_iff_idempotent C _ S.disk_unit).mpr
      (h.symm.trans (congrArg close S.sew_unit))
    exact ⟨ha, (oneCore_sewing_iff G C arc _ _ _ _ rfl rfl _ S.disk_unit ha).mp
      ((congrArg close S.sew_unit).trans ha)⟩
  · intro ⟨ha, _⟩
    exact (congrArg close S.sew_unit).trans
      ((core_identity_iff_idempotent C _ S.disk_unit).mp ha).symm

end OneCore
end ExoticS4.MarkedMeridionalCut
