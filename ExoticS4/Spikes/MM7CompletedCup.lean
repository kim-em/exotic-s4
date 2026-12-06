module

public import ExoticS4.Spikes.T6
public import ExoticS4.Lib.Movie.MM7RecutRealizations
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7
public import ExoticS4.Lib.Gl2.Tangle.Movie.R1RightCollar

/-!
# Completed-cup measurement on the T6 cut word

The checkerboard-outgoing tab is physically incoming (#368). In the common
closure the through strip and newest circle are dual; the old returning
circle is ordinary. ETW 1400–1465 and 1622–1626 give the native cup,
decorated cup and cap-saddle. We evaluate those foams in one doubled
disk using BHPW 1444–1492. See the worked chart in the R10 report.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.MM7CompletedCup

open Movie Movie.MM7Endpoints Gl2 Gl2.Tangle FoamCat MovieMove
open R1Bordered.RightCollar (rect)

set_option backward.isDefEq.respectTransparency false

/-- On the center of the actual bigon scene the undisturbed plane is
horizontal graph against u². The two positive roots bound the two lobes. -/
theorem bigon_plane (u : ℝ) (hu : u ^ 2 ≤ 1) :
    Scene.bigon.mirror u =
      (u * ((1 / 16 : ℝ) - u ^ 2) * (u ^ 2 - (1 / 64 : ℝ)), u ^ 2) := by
  simp only [Scene.mirror, Scene.plane, ExceptionalBranchMovies.strand,
    ProjectionBranch.MM7.relativeHeight_eq _ _ hu, Scene.level, ProjectionBranch.MM7.height,
    Prod.mk.injEq, and_true]
  ring

/-- In the upper lobe the positive-depth branch rises on the right and in
the lower lobe it rises on the left. The other branch is its reflection.
Thus the older circle winds counterclockwise and the new circle clockwise. -/
theorem lobe_sides (u : ℝ) (hu : 0 < u) (ha : u < 1 / 4) :
    (1 / 8 < u → 0 < (Scene.bigon.mirror u).1) ∧
      (u < 1 / 8 → (Scene.bigon.mirror u).1 < 0) := by
  have ha' : u ^ 2 < 1 / 16 := by nlinarith [sq_lt_sq' (by linarith : -(1/4 : ℝ) < u) ha]
  rw [bigon_plane _ (by linarith)]
  constructor
  · intro h
    exact mul_pos (mul_pos hu (sub_pos.mpr ha')) (sub_pos.mpr (by
      nlinarith [sq_lt_sq' (by linarith : -u < (1/8 : ℝ)) h]))
  · intro h
    exact mul_neg_of_pos_of_neg (mul_pos hu (sub_pos.mpr ha')) (sub_neg.mpr (by
      nlinarith [sq_lt_sq' (by linarith : -(1/8 : ℝ) < u) h]))

/-- One clockwise disk. Its top arm contains the through strip, the bottom
arm contains the inner circle, and the eastern connection misses the old circle. -/
def red (x y : ℤ) : Prop :=
  rect (-4) 6 6 11 x y ∨ rect 3 6 (-6) 11 x y ∨ rect (-4) 6 (-6) 0 x y

/-- Incoming blue cells at a critical point. The two fingers are the
two local smoothing changes. Before a cylinder or death we keep the circle;
before a birth we omit it. The outer blue rectangle closes the through strip. -/
def blueWhite (old new top bottom : Bool) (x y : ℤ) : Prop :=
  rect (-8) 8 (-9) 9 x y ↔
    ((old ∧ rect (-2) 2 2 5 x y) ∨ (new ∧ rect (-2) 2 (-5) (-2) x y) ∨
    (top ∧ rect (-1) 1 5 9 x y) ∨ (bottom ∧ rect (-1) 1 (-2) 2 x y))

/-- The shaded cells of the two-resolution square after adding red. -/
def white (top bottom : Bool) (x y : ℤ) : Prop := blueWhite true true top bottom x y ↔ ¬red x y

/-- On the common parallel smoothing the actual through tangent points west
at the top edge, the upper circle points west there and the lower circle east.
Test the cells on the left of these three tangents. -/
theorem blue_arrows : white false false 0 8 ∧ white false false 0 4 ∧ white false false 0 (-2) := by
  norm_num [white, blueWhite, red, rect]

/-- The eastward top return has white to its north and the disk to its south.
At the upper and lower short edges the white neighbours on the exposed
sides occur exactly when the corresponding finger has been joined. -/
theorem active_edges (top bottom : Bool) (x : ℤ) (lo : -4 ≤ x) (hi : x < 3) :
    white top bottom x 11 ∧
    (white top bottom x 5 ↔ top ∧ -1 ≤ x ∧ x < 1) ∧
    (white top bottom x 0 ↔ bottom ∧ -1 ≤ x ∧ x < 1) := by
  cases top <;> cases bottom <;> simp [white, blueWhite, red, rect] <;> omega

open Classical in
/-- Signed dot on a blue marking under the one disk, BHPW (5.7). -/
def dotSign (x y : ℤ) : ℤ := if red x y then -1 else 1

open Classical in
/-- At a Morse point the clockwise disk contributes only at even distance
from the solid return, which belongs to the blue-white region. -/
def morseSign (old new top bottom : Bool) (x y : ℤ) : ℤ :=
  if red x y ∧ blueWhite old new top bottom x y then -1 else 1

/-- At the nested negative R1 the old-circle strand is ordinary and the
new circle is dual. The birth is measured before the new circle appears.
Changing the smoothing of the spectator crossing leaves all three readings fixed. -/
theorem inner_signs (top : Bool) :
    dotSign (-2) 3 = 1 ∧ dotSign 0 (-2) = -1 ∧ morseSign true false top false 0 (-3) = 1 := by
  cases top <;> norm_num [dotSign, morseSign, red, blueWhite, rect]

/-- The old undotted cup and its cap are outside red. After that cap the
band between the new circle and the through strip can run along the eastern
arm. Its incoming gap is black in the blue-only shading. -/
theorem other_signs :
    morseSign false false false false 0 3 = 1 ∧ morseSign true true false false 0 3 = 1 ∧
      morseSign false true false false 3 1 = 1 := by
  norm_num [morseSign, red, blueWhite, rect]

/-- The cap-saddle corridor has a vertical lane in the eastern arm and two
horizontal joining segments. After the old cap the entire open corridor
has red above the incoming black blue-only region. Its endpoints touch
the newest circle and the through strand. -/
theorem merge_lane (x y : ℤ)
    (h : (y = -4 ∧ 2 ≤ x ∧ x ≤ 4) ∨ (x = 4 ∧ -4 ≤ y ∧ y ≤ 8) ∨
         (y = 8 ∧ 0 ≤ x ∧ x ≤ 4)) :
    red x y ∧ ¬blueWhite false true false false x y := by
  simp [red, blueWhite, rect]
  omega

open Classical in
/-- The two short red edges land on the same clockwise boundary. The
pocket ray is tested at either end of the gap between the indicated fingers.
There is no other projected red loop. -/
def completion (upper : Bool) : R1Bordered.Completion where
  surrounding := []
  edgeLoop := ⟨decide (0 < normalArea (if white false false 0 11 then 1 else -1, 0) (0, -1)),
    let y := if upper then 5 else 0
    decide (¬ (blueWhite true true upper (!upper) 0 y ↔ blueWhite true true upper (!upper) 1 y))⟩

theorem exponents (upper : Bool) :
    (completion upper).edgeLoop = ⟨false, true⟩ ∧
      (completion upper).zipExponent = 0 ∧ (completion upper).unzipExponent = 0 := by
  cases upper <;> norm_num [completion, white, blueWhite, red, rect, normalArea,
    R1Bordered.Completion.zipExponent, R1Bordered.Completion.unzipExponent]

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

open CategoryTheory MovieTool MM7Recut MM7Endpoints.ProductCylinder

/-- The native X+Y after moving both dots to the common completed cup.
This measurement uses the two actual dot incidences before composing any
of the three MM7 events. -/
def innerCup (top : Bool) (X : FoamCat P k Unit) (a : X.E) : X.shiftBy (-1) ⟶ X.circleObject :=
  morseSign true false top false 0 (-3) •
    (dotSign 0 (-2) • X.circleDotCup + dotSign (-2) 3 • (R10.dot X a ≫ X.circleCup))

theorem innerCup_eq (top : Bool) (X : FoamCat P k Unit) (a : X.E) :
    innerCup top X a = -R10.insert X a := by
  simp only [innerCup, (inner_signs top).1, (inner_signs top).2.1, (inner_signs top).2.2,
    one_smul, neg_one_zsmul, R10.insert, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]

/-- The old positive inclusion and the surviving R2 cap-saddle, each
read before forming the total composite. -/
theorem outer_entry (s t : Bool) :
    morseSign false false false false 0 3 • (((P.r t)⁻¹ : Rˣ) : R) =
      (positiveCurlInclusionFoam (P := P) (k := k)).val (fun _ => s) (curlState s t) := by
  rw [positiveInsertion_entry, other_signs.1, one_smul]

/-- Agreeing pigments on the band contribute the saddle root, and the
removed old circle contributes its cap root. -/
theorem removal_entry (s t : Bool) :
    (morseSign true true false false 0 3 * morseSign false true false false 3 1) •
        (Web.chi (s = !t) * (((P.r t)⁻¹ : Rˣ) : R) * (P.r s : R)) =
      ((MM7.finalRemoval (P := P) (k := k)).f (true, false) ()).val
        (nestedState s t) (fun _ => s) := by
  rw [MM7.finalRemoval_entry, other_signs.2.1, other_signs.2.2, one_mul, one_smul]

/-- Move the measured decorated cup back into the same actual cut
presentation as the negative insertion at the inner crossing. -/
def innerFoam (top : Bool) :
    (curlStrand (P := P) (k := k)).shiftBy (-1) ⟶ negCurl.X.X false :=
  (curlStrandIso (-1)).inv ≫ innerCup top curlCore () ≫
    (curlCircleIso 0).hom ≫ eqToHom negCurl_first.symm

theorem innerFoam_eq (top : Bool) :
    innerFoam (P := P) (k := k) top = -negativeCurlInclusionFoam := by
  simp only [innerFoam, innerCup_eq, R10.insert, R10.dot, curlCoreDot,
    negativeCurlInclusionFoam, Preadditive.neg_comp, Preadditive.comp_neg]

/-- The inner R1 has only one nonzero resolution component. Its matrix
is the charted native cup, including both dots and the birth sign. -/
def localBlock (top : Bool) : ∀ (j : Bool),
    (curlStrand (P := P) (k := k)).shiftBy (-1) ⟶ negCurl.X.X j
  | false => innerFoam top
  | true => 0

/-- Promote the measured two components to the inner R1 chain map. -/
def localInclusion (top : Bool) : ReidemeisterDiagram.negativeStrand.complex ⟶
    (ReidemeisterDiagram.negativeCurl (P := P) (k := k)).complex :=
  ofEntries (fun _ j => (localBlock top j).val) (Cx.smulMap (-1 : k) negativeCurlInclusion)
    (by rintro ⟨⟩ j; cases j <;>
        simp only [Cx.smulMap, neg_one_smul, negativeCurlInclusion, localBlock, innerFoam_eq,
          neg_zero])

theorem localInclusion_eq (top : Bool) :
    localInclusion (P := P) (k := k) top = Cx.smulMap (-1 : k) negativeCurlInclusion :=
  ofEntries_eq _ _ _

/-- The spectator crossing can occupy either cube resolution. -/
theorem localInclusion_spectator :
    localInclusion (P := P) (k := k) true = localInclusion false :=
  (localInclusion_eq true).trans (localInclusion_eq false).symm

/-- Insert the local chain map in the returning-arc exterior with its
actual raw offset. Both spectator slices have the same measured cup. -/
def placedInclusion :=
  (shiftCx (P := P) (k := k) 1).map
    (secondExterior.map (X := ReidemeisterDiagram.negativeStrand)
      (Y := ReidemeisterDiagram.negativeCurl) (localInclusion false))

theorem placedInclusion_eq :
    placedInclusion (P := P) (k := k) = Cx.smulMap (-1 : k) MM7.secondInsertion := by
  rw [placedInclusion, localInclusion_eq]
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  dsimp only [MM7.secondInsertion, secondExterior, DiagramContext.map, shiftCx, Cx.map,
    CategoryTheory.Functor.mapMat_, Pairing.tensorMap, Pairing.matMap, Cx.smulMap]
  simp only [neg_one_smul, Pairing.map_neg_right, CategoryTheory.Functor.map_neg]

private theorem smul_left {C : Type} {A B D : Cx (FoamCat P k C)} (c : k)
    (f : A ⟶ B) (g : B ⟶ D) :
    Cx.smulMap c f ≫ g = Cx.smulMap c (f ≫ g) :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => by
    change (∑ t, (c • f.f i t) ≫ g.f t j) = c • ∑ t, f.f i t ≫ g.f t j
    simp only [Linear.smul_comp, Finset.smul_sum])

private theorem smul_right {C : Type} {A B D : Cx (FoamCat P k C)} (c : k)
    (f : A ⟶ B) (g : B ⟶ D) :
    f ≫ Cx.smulMap c g = Cx.smulMap c (f ≫ g) :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => by
    change (∑ t, f.f i t ≫ (c • g.f t j)) = c • ∑ t, f.f i t ≫ g.f t j
    simp only [Linear.comp_smul, Finset.smul_sum])

/-- The event-by-event comparison on the displayed completion, at the
exact shifted strand endpoints of the T6 loop. -/
def moving (ref : ℤ) : (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex ⟶
    ReidemeisterDiagram.positiveStrand.complex :=
  evalStart (template .e0 ref) ≫ positiveCurlInclusion ≫ evalFirst (template .e1 ref) ≫
    placedInclusion ≫ (shiftCx 1).map (evalBigon (template .e2 ref)) ≫
    MM7.finalRemoval ≫ evalEnd (template .e3 ref)

theorem moving_eq_identity (ref : ℤ) : moving (P := P) (k := k) ref =
    𝟙 ReidemeisterDiagram.positiveStrand.complex := by
  unfold moving
  rw [show evalStart (P := P) (k := k) (template .e0 ref) = 𝟙 _ from ofEntries_eq _ _ _,
    Category.id_comp,
    show evalFirst (P := P) (k := k) (template .e1 ref) = e1.iso.hom from ofEntries_eq _ _ _,
    show evalBigon (P := P) (k := k) (template .e2 ref) = e2.iso.hom from ofEntries_eq _ _ _,
    offset_hom, show evalEnd (P := P) (k := k) (template .e3 ref) = e3.hom from ofEntries_eq _ _ _,
    placedInclusion_eq, smul_left, smul_right, smul_right]
  change Cx.smulMap (-1 : k) (MM7.moving (P := P) (k := k)) = _
  rw [MM7.moving_eq_minus_identity]
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  simp only [Cx.smulMap, neg_one_smul, neg_neg]

end ExoticS4.Spikes.MM7CompletedCup
