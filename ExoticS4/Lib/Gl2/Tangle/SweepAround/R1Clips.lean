/-
The support of the actual R1 sweep clips (MWW Lemma 3.8).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ContextGrading
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ZeroSupport

/-!
# The R1 end clips have external degree zero

MWW arXiv:1907.12194, Lemma 3.8 (`k7-mww.txt`, lines 511–517), uses that
the four R1 clips in (3.1) preserve the internal and external homological
degrees separately and have only external-degree-zero components. We prove
this for the actual existing shaded R1 events and their placement in every
`DiagramContext`. The resulting endpoint restriction discards degree-changing
entries of any middle matrix, as used in §3.6 (lines 713–722).
No new Reidemeister maps are defined or selected.

The retained strands have quantum shifts `1` and `-1` in F's framed
convention (lines 1281–1282). All statements below retain those endpoints;
there is no identification of the two differently shifted strands. The
comparison with MWW's oriented clips and the framed geometric sweep
realization remain obligations. In particular a same-placement R1 round trip
is not asserted to be the spherical sweep.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterEvent

open CategoryTheory SweepAround

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Select the four existing R1 directions, excluding the R2 and R3 events. -/
def IsR1 {C : Type} {X Y : Diagram P k C} : ReidemeisterEvent X Y → Prop
  | .r1PositiveRemove => True
  | .r1PositiveInsert => True
  | .r1NegativeRemove => True
  | .r1NegativeInsert => True
  | .r2AntiparallelRemove => False
  | .r2AntiparallelInsert => False
  | .r2ParallelRemove => False
  | .r2ParallelInsert => False
  | .r3NegativeForward => False
  | .r3NegativeBackward => False
  | .r3PositiveForward => False
  | .r3PositiveBackward => False
  | .r3MixedForward _ _ => False
  | .r3MixedBackward _ _ => False

/-- All four actual R1 maps are supported in homological degree zero at
both local endpoints, before placing them in an exterior (MWW Lemma 3.8). -/
theorem r1_local_zero {C : Type} {X Y : Diagram P k C}
    (e : ReidemeisterEvent X Y) (he : e.IsR1)
    (i : X.complex.X.ι) (j : Y.complex.X.ι) (h : e.map.f i j ≠ 0) :
    X.complex.deg i = 0 ∧ Y.complex.deg j = 0 := by
  cases e <;> first
    | exact he.elim
    | exact ⟨(add_zero _).symm.trans (map _ |>.deg i j h).symm, rfl⟩
    | exact ⟨rfl, (map _ |>.deg i j h).trans (add_zero 0)⟩

/-- MWW Lemma 3.8 for the actual R1 event movie in any presented exterior:
internal degree is preserved and both external degrees are zero on support. -/
theorem r1_clip_support {C D : Type} {X Y : Diagram P k C}
    (e : ReidemeisterEvent X Y) (he : e.IsR1) (H : DiagramContext P k C D)
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι)
    (h : ((Movie.inContext H (.event e)).map map).f i j ≠ 0) :
    H.internalDegree X i = H.internalDegree Y j ∧
      H.externalDegree X i = 0 ∧ H.externalDegree Y j = 0 :=
  ⟨H.map_preserves_internal e.map i j h,
    H.map_external_zero e.map (e.r1_local_zero he) i j h⟩

/-- The forbidden external-degree components of each placed R1 movie vanish
exactly as foam arrows, without quotienting signs or specializing parameters. -/
theorem r1_clip_entry_eq_zero {C D : Type} {X Y : Diagram P k C}
    (e : ReidemeisterEvent X Y) (he : e.IsR1) (H : DiagramContext P k C D)
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι)
    (h : H.externalDegree X i ≠ 0 ∨ H.externalDegree Y j ≠ 0) :
    ((Movie.inContext H (.event e)).map map).f i j = 0 :=
  Classical.byContradiction fun hn => h.elim
    (fun hi => hi (e.r1_clip_support he H i j hn).2.1)
    (fun hj => hj (e.r1_clip_support he H i j hn).2.2)

/-- With actual R1 movies at both ends, only the grade-preserving part of
any intervening foam matrix contributes (MWW §3.6, lines 713–722).
The middle matrix is not assumed to be filtered or even a chain map. -/
theorem r1_sandwich_gradePart {C C' D : Type}
    {X₀ X₁ : Diagram P k C} {Y₀ Y₁ : Diagram P k C'}
    (e : ReidemeisterEvent X₀ X₁) (he : e.IsR1) (H : DiagramContext P k C D)
    (r : ReidemeisterEvent Y₀ Y₁) (hr : r.IsR1) (J : DiagramContext P k C' D)
    (m : (H.plug X₁).complex.X ⟶ (J.plug Y₀).complex.X) :
    ((H.map e.map).f ≫ m) ≫ (J.map r.map).f =
      ((H.map e.map).f ≫
        gradePart (H.externalDegree X₁) (J.externalDegree Y₀) m) ≫ (J.map r.map).f :=
  zeroSupported_sandwich m
    (fun i j h => (e.r1_clip_support he H i j h).2.2)
    (fun j l h => (r.r1_clip_support hr J j l h).2.1)

end ExoticS4.Gl2.Tangle.ReidemeisterEvent
