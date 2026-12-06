/-
Annular two-piece sewing along the empty-configuration page seams.
Route S K.10b; blueprint F §5.9 item 6(ii); X l.3211–3233, 5729–5741.
-/
module

public import ExoticS4.Lib.Strict.MonoidalTensor

/-!
# Three-face and four-face annular sewing

The two pieces use opposite face types at each seam. The concentric and
overlay monoidal products enter as independent parameters. The construction
takes joint strict actions on the two annular pieces.
-/

@[expose] public section
noncomputable section

namespace ExoticS4.Strict.AnnularFaceGluing

variable {k : Type} [CommRing k]

/-- Three seams of a pair of pants, in order inner, front, outer on the right-action piece
and outer, back, inner on the left-action piece (blueprint F §5.9 item 6(ii)). -/
def pantsSeam (concentric overlay : StrictMonoidalDGCat k) : DGBicat k :=
  ((concentric.tensor overlay).tensor concentric).toDGBicat

/-- Four seams of a four-holed sphere, in order inner, front, outer, back on the right-action
piece and outer, back, inner, front on the left-action piece (blueprint F §5.9 item 6(ii)). -/
def fourHoledSeam (concentric overlay : StrictMonoidalDGCat k) : DGBicat k :=
  (((concentric.tensor overlay).tensor concentric).tensor overlay).toDGBicat

/-- The category sewn from the two annular pieces with the prescribed three-face actions. -/
def pants (concentric overlay : StrictMonoidalDGCat k)
    (right : (pantsSeam concentric overlay).RightFamily)
    (left : (pantsSeam concentric overlay).LeftFamily) : DGCat k :=
  DGBicat.relTensor right left

/-- The category sewn from the two annular pieces with the prescribed four-face actions. -/
def fourHoled (concentric overlay : StrictMonoidalDGCat k)
    (right : (fourHoledSeam concentric overlay).RightFamily)
    (left : (fourHoledSeam concentric overlay).LeftFamily) : DGCat k :=
  DGBicat.relTensor right left

end ExoticS4.Strict.AnnularFaceGluing
