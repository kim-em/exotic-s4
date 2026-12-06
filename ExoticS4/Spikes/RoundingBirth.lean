module

public import ExoticS4.Lib.Gl2.Tangle.Quantum
public import ExoticS4.Lib.Gl2.Tangle.Local
public import ExoticS4.Lib.Gl2.Tangle.Morse
public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Homological.DGCat.Yoneda

/-!
# Sliding a disk birth through a cut

For representable product caps the equatorial reading has one cup and one
cap. The missed-sphere reading has their composite and an identity. We
compare the two *in the bar complex* before contracting the product caps.
The object shifts retain the two Morse degrees (F l.197–209, 692–698,
709–713, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.RoundingBirth

open CategoryTheory DGCat Gl2 Gl2.Tangle Gl2.Tangle.FoamCat TensorProduct

variable {R k B : Type} [CommRing R] [Invertible (2 : R)] [CommRing k]
  [Algebra k R] {P : Pigments R} {I : Type} (W : I → FoamCat P k B)

/-- Read each shifted web as the crossingless one-term complex. -/
abbrev cx (i : I) := Cx.single (W i) 0

local notation "D" => dgCatOn (cx W)

/-- A foam between shifted webs as an actual closed matrix on the two
single-term complexes (F l.1272–1283). -/
def letter {i j : I} (f : W i ⟶ W j) : ((D).Hom i j).V :=
  matrixIncl (cx W i) (cx W j) (Cx.singleMap f 0).f

theorem letter_closed {i j : I} (f : W i ⟶ W j) :
    ((D).Hom i j).d (letter W f) = 0 :=
  (matrixIncl_d (cx W i) (cx W j) (Cx.singleMap f 0).f).trans
    ((congrArg (matrixIncl (cx W i) (cx W j)) (Cx.Hom.closed (Cx.singleMap f 0))).trans
      (map_zero _))

/-- Composition of two one-term foam matrices reads the glued foam
(F l.692–698). -/
theorem letter_comp {i j l : I} (f : W i ⟶ W j) (g : W j ⟶ W l) :
    (D).compL i j l (letter W g) (letter W f) = letter W (f ≫ g) :=
  ((TensorProduct.lift.tmul _ _).trans (matrixIncl_comp _ _ _ _ _)).trans
    (congrArg (matrixIncl (cx W i) (cx W l)) (funext fun a => funext fun b =>
      (Mat_.comp_apply _ _ a b).trans (Fintype.sum_unique (ι := Unit) _)))

/-- The two cuts index different objects. The equatorial representative
minus the missed-component representative is the differential of the word
whose letter is the disk itself (F l.692–698). -/
theorem cut_boundary {i j l : I} (f : W i ⟶ W j) (g : W j ⟶ W l) :
    let M := coyoneda (D) l
    let L := yoneda (D) i
    (barTensor M L).d (crossingWord M L (letter W g) (letter W f) ((D).id i)) =
      (barPair M L j).f (letter W g ⊗ₜ[k] letter W f) -
      (barPair M L i).f (letter W (f ≫ g) ⊗ₜ[k] (D).id i) :=
  let M := coyoneda (D) l
  let L := yoneda (D) i
  have lower : L.actL i j (letter W f) ((D).id i) = letter W f :=
    (yoneda_actL (D) i i j _ _).trans ((D).compL_id i j _)
  have upper : M.actR i j (letter W g) (letter W f) = letter W (f ≫ g) :=
    letter_comp W f g
  by simpa only [lower, upper] using
       crossingWord_boundary M L (letter W g) (letter W f) ((D).id i)
         (letter_closed W g) (letter_closed W f) ((D).id_closed i)

/-- The length-zero class of a pair of one-term foams at its actual index.
The outer objects and the seam object may all be different (F l.692–698). -/
def cutClass {i j l : I} (f : W i ⟶ W j) (g : W j ⟶ W l) :
    (barTensor (coyoneda (D) l) (yoneda (D) i)).H :=
  (barPair (coyoneda (D) l) (yoneda (D) i) j).mapH₂
    (((D).Hom j l).cls _ (letter_closed W g)) (((D).Hom i j).cls _ (letter_closed W f))

/-- The missed-component representative is the co-Yoneda section of the
single glued arrow (F l.634–641, 692–698). -/
def belowClass {i l : I} (h : W i ⟶ W l) :
    (barTensor (coyoneda (D) l) (yoneda (D) i)).H :=
  (yonedaUnit (coyoneda (D) l) i).mapH (((D).Hom i l).cls _ (letter_closed W h))

theorem cutClass_eq_belowClass {i j l : I} (f : W i ⟶ W j) (g : W j ⟶ W l) :
    cutClass W f g = belowClass W (f ≫ g) := by
  simpa only [cutClass, belowClass, GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls] using
    (barTensor (coyoneda (D) l) (yoneda (D) i)).cls_eq_of_sub_eq_d
      ((barPair (coyoneda (D) l) (yoneda (D) i) j).map_closed
        (GComplex.tensor_closed (letter_closed W g) (letter_closed W f)))
      ((yonedaUnit (coyoneda (D) l) i).map_closed (letter_closed W (f ≫ g))) _
      (cut_boundary W f g)

/-- The two empty-link gradings and the circle between the two hemispheres
(F l.206–207, 692–698). -/
inductive SphereIndex
  | source
  | equator
  | target

open SphereIndex

/-- Crossingless product kernels with a spectator. The undotted composite
has quantum degree −2, while a dotted cap returns to the source shift. -/
def sphereWeb (X : FoamCat P k B) : SphereIndex → FoamCat P k B
  | source => X.shiftBy 1
  | equator => X.circleObject
  | target => X.shiftBy (-1)

/-- At the equator the two separate disks pair to zero in the derived
bar cohomology itself (F l.692–698, 709–713). -/
theorem undotted (X : FoamCat P k B) :
    cutClass (sphereWeb X) (i := source) (j := equator) (l := target)
      X.circleCup X.circleCap = belowClass (sphereWeb X) (i := source) (l := target) 0 :=
  (cutClass_eq_belowClass (sphereWeb X) (i := source) (j := equator) (l := target)
    X.circleCup X.circleCap).trans (congrArg (belowClass (sphereWeb X) (i := source) (l := target))
      X.circleCup_cap)

/-- The same cut change with a dot confined to the upper hemisphere
gives the co-Yoneda section of the identity (F l.692–698, 709–713). -/
theorem dotted (X : FoamCat P k B) :
    cutClass (sphereWeb X) (i := source) (j := equator) (l := source)
      X.circleCup X.circleDotCap =
      belowClass (sphereWeb X) (i := source) (l := source) (𝟙 (X.shiftBy 1)) :=
  (cutClass_eq_belowClass (sphereWeb X) (i := source) (j := equator) (l := source)
    X.circleCup X.circleDotCap).trans
    (congrArg (belowClass (sphereWeb X) (i := source) (l := source)) X.circleCup_dotCap)

/-- The missed undotted sphere and hence the equatorial reading have zero
class, before product-kernel contraction (F l.692–698). -/
theorem belowClass_zero {i l : I} :
    belowClass W (i := i) (l := l) 0 = 0 :=
  have hz : letter W (i := i) (j := l) 0 = 0 := map_zero (matrixIncl (cx W i) (cx W l))
  have hc := (((D).Hom i l).cls_eq_zero_iff_exists _ (letter_closed W (i := i) (j := l) 0)).2
    ⟨0, (map_zero _).trans hz.symm⟩
  (congrArg (yonedaUnit (coyoneda (D) l) i).mapH hc).trans (map_zero _)

end ExoticS4.Spikes.RoundingBirth
