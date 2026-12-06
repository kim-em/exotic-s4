/- Comparing the two endpoint presentations of MM14 (Bar-Natan l.1930–1938). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14Cylinder
public import ExoticS4.Lib.Gl2.Tangle.MorseGeneration

/-!
# Cut cylinders and the MM14 endpoint comparison

The termwise cylinder between the two cuts is independent of R2
cancellation. Its compression to the common interval-plus-circle object
detects its homotopy class.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM14

open CategoryTheory Equiv
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Both cuts of either alignment use the same two crossing coordinates. -/
def cutIndex (parallel b : Bool) :
    Bool × Bool ≃ (bigon (P := P) (k := k) parallel b).complex.X.ι := by
  cases parallel <;> exact Equiv.refl _

/-- The same actual diagram complex with its two crossing indices exposed. -/
def cutCube (parallel b : Bool) : Cx (FoamCat P k Unit) :=
  Cx.reindex (bigon (P := P) (k := k) parallel b).complex (Bool × Bool) (cutIndex parallel b)

/-- The unsigned smoothing labels in the actual signed crossing order. -/
def cutSmoothing (parallel a : Bool) : Bool := if parallel then !a else a

/-- Both cut presentations have the same degree before any cancellation. -/
def cutDegree (p : Bool × Bool) : ℤ := (bif p.1 then 0 else -1) + (bif p.2 then 1 else 0)

/-- The chart which records the closed web and its actual stored shift. -/
def vertexChart (parallel b : Bool) (p : Bool × Bool) :
    (cutCube (P := P) (k := k) parallel b).X.X p ≅
      ⟨Bool ⊕ Bool, closedResolution b (cutSmoothing parallel p.1) (cutSmoothing parallel p.2),
        cutDegree p⟩ :=
  by
    cases parallel
    · exact eqToIso (closed_vertex (P := P) (k := k) false b p.1 p.2)
    · exact eqToIso (closed_vertex (P := P) (k := k) true b p.1 p.2)

/-- The actual termwise identification is obtained by conjugating the cut
exchange from the common closed web charts. -/
def endpointTermCylinder (parallel : Bool) (p : Bool × Bool) :
    (cutCube (P := P) (k := k) parallel false).X.X p ≅
      (cutCube parallel true).X.X p :=
  vertexChart parallel false p ≪≫
    termCylinder (cutSmoothing parallel p.1) (cutSmoothing parallel p.2) (cutDegree p) ≪≫
    (vertexChart parallel true p).symm

/-- The signed matrix of the crossing cube, written on its fixed arc labels.
The first crossing is positive in both alignments. -/
def signedDifferentialMatrix {C : Type} (W : Web C (Bool ⊕ Bool)) (p q : Bool × Bool) :
    Matrix (Bool ⊕ Bool → Bool) (Bool ⊕ Bool → Bool) R :=
  if p.1 = false ∧ q.1 = true ∧ p.2 = q.2 then
    W.saddleMat P (activeArc false false) (activeArc false true)
  else if p.2 = false ∧ q.2 = true ∧ p.1 = q.1 then
    if p.1 then W.saddleMat P (activeArc true false) (activeArc true true)
    else -(W.saddleMat P (activeArc true false) (activeArc true true))
  else 0

/-- The signed crossing matrix after closure at the specified cut. -/
def cutDifferentialMatrix (parallel b : Bool) (p q : Bool × Bool) :
    Matrix (Bool ⊕ Bool → Bool) (Bool ⊕ Bool → Bool) R :=
  signedDifferentialMatrix (P := P)
    (closedResolution b (cutSmoothing parallel p.1) (cutSmoothing parallel p.2)) p q

omit [Invertible (2 : R)] in
/-- The complete signed block equation for the cut exchange, including
the zero entries of the differential. -/
theorem cutDifferentialMatrix_square (parallel : Bool) (p q : Bool × Bool) :
    let s := cutSmoothing parallel p.1
    let t := cutSmoothing parallel p.2
    let s' := cutSmoothing parallel q.1
    let t' := cutSmoothing parallel q.2
    cutDifferentialMatrix (P := P) parallel false p q ⬝
        (closedResolution false s' t').relabelMat (exchangeArcs s' t') =
      (closedResolution false s t).relabelMat (exchangeArcs s t) ⬝
        cutDifferentialMatrix (P := P) parallel true p q := by
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;> cases parallel
  all_goals simp only [cutDifferentialMatrix, signedDifferentialMatrix, cutSmoothing,
    Bool.false_eq_true, Bool.true_eq_false,
    Bool.not_false, Bool.not_true, and_self, and_true, and_false,
    ite_false, ite_true, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg]
  all_goals try apply congrArg Neg.neg
  all_goals first
    | exact closedSaddle_square (P := P) false false false
    | exact closedSaddle_square (P := P) false false true
    | exact closedSaddle_square (P := P) false true false
    | exact closedSaddle_square (P := P) false true true
    | exact closedSaddle_square (P := P) true false false
    | exact closedSaddle_square (P := P) true false true
    | exact closedSaddle_square (P := P) true true false
    | exact closedSaddle_square (P := P) true true true

/-- The actual differential written between the displayed closed web charts. -/
def cutDifferential (parallel b : Bool) (p q : Bool × Bool) :
    (⟨Bool ⊕ Bool, closedResolution b (cutSmoothing parallel p.1) (cutSmoothing parallel p.2),
        cutDegree p⟩ : FoamCat P k Unit) ⟶
      ⟨Bool ⊕ Bool, closedResolution b (cutSmoothing parallel q.1) (cutSmoothing parallel q.2),
        cutDegree q⟩ :=
  (vertexChart parallel b p).inv ≫ (cutCube parallel b).d p q ≫
    (vertexChart parallel b q).hom

/-- A direct comparison of the crossing differentials with the signed saddle
matrices yields the endpoint chain isomorphism of the actual cut cubes. -/
def cutCubeIso (parallel : Bool)
    (h : ∀ b p q, (cutDifferential (P := P) (k := k) parallel b p q).val =
      cutDifferentialMatrix (P := P) parallel b p q) :
    cutCube (P := P) (k := k) parallel false ≅ cutCube parallel true :=
  Cx.coordinateIso (cutCube (P := P) (k := k) parallel false) (cutCube parallel true)
    (Equiv.refl _) (endpointTermCylinder parallel) (fun p => by cases parallel <;> rfl) (by
      intro p q
      let c := fun a : Bool × Bool =>
        termCylinder (P := P) (k := k) (cutSmoothing parallel a.1) (cutSmoothing parallel a.2)
          (cutDegree a)
      have hc : cutDifferential parallel false p q ≫ (c q).hom =
          (c p).hom ≫ cutDifferential parallel true p q := by
        apply FoamCat.hom_ext
        rw [FoamCat.comp_val, FoamCat.comp_val, h false p q, h true p q]
        simpa only [c, termCylinder_val] using
          cutDifferentialMatrix_square (P := P) parallel p q
      change (cutCube parallel false).d p q ≫ (endpointTermCylinder parallel q).hom =
        (endpointTermCylinder parallel p).hom ≫ (cutCube parallel true).d p q
      simpa only [cutDifferential, endpointTermCylinder, c, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (fun f => (vertexChart parallel false p).hom ≫ f ≫
          (vertexChart parallel true q).inv) hc)

/-- Transport the checked cut cube isomorphism to the original endpoints. -/
def cutEndpointIso (parallel : Bool)
    (h : ∀ b p q, (cutDifferential (P := P) (k := k) parallel b p q).val =
      cutDifferentialMatrix (P := P) parallel b p q) :
    (bigon (P := P) (k := k) parallel false).complex ≅ (bigon parallel true).complex :=
  (Cx.reindexIso _ _ (cutIndex parallel false)).symm ≪≫ cutCubeIso parallel h ≪≫
    Cx.reindexIso _ _ (cutIndex parallel true)

/-- On the surviving middle web the cut exchange swaps the two original
boundary coordinates. In the cut presentations this keeps the interval and
circle colours on their respective components. -/
theorem survivorState_exchange (σ : Bool → Bool) :
    exchangedColour false true (FoamCat.RII.expandC σ) =
      FoamCat.RII.expandC (σ ∘ swap false true) := by
  funext a
  rcases a with ((_ | _) | (_ | _)) <;> rfl

/-- On the other middle web the cut exchange leaves the internal bigon circle
pigment fixed and exchanges the two boundary coordinates. -/
theorem circleState_exchange (σ : Option Bool → Bool) :
    exchangedColour true false (FoamCat.RII.expandB σ) =
      FoamCat.RII.expandB (σ ∘ Option.map (swap false true)) := by
  funext a
  rcases a with ((_ | _) | (_ | _)) <;> rfl

private theorem survivorState_adm (b : Bool) (σ : Bool → Bool) :
    (closedResolution b false true).Adm (FoamCat.RII.expandC σ) := by
  rw [closedState_iff]
  intro a ha
  rcases a with ((_ | _) | (_ | _)) <;> rfl

/-- The survivor entry of the cut cylinder is exactly the exchange of its
two colour coordinates, with coefficient one. -/
theorem survivorCylinder_apply (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (termCylinder (P := P) (k := k) false true 0).hom.val (FoamCat.RII.expandC σ) τ =
      Web.chi (τ = FoamCat.RII.expandC (σ ∘ swap false true)) := by
  rw [termCylinder_val, Web.relabelMat]
  exact Web.chi_congr
    ⟨fun h => (survivorState_exchange σ).symm ▸
      ((exchangeArcs false true).eq_comp_symm _ _).mpr h.2,
      fun h => ⟨survivorState_adm false σ,
        ((exchangeArcs false true).eq_comp_symm _ _).mp
          (h.trans (survivorState_exchange σ).symm)⟩⟩

/-- Compress a map between the cuts to the common interval and circle. -/
def compressEndpoint (parallel : Bool)
    (φ : (bigon (P := P) (k := k) parallel false).complex ⟶
      (bigon parallel true).complex) :
    Cx.single (FoamCat.curlCore (P := P) (k := k)).circleObject 0 ⟶
      Cx.single FoamCat.curlCore.circleObject 0 :=
  (toCircle parallel false).inv ≫ φ ≫ (toCircle parallel true).hom

/-- Equality to the identity on the common survivor determines the homotopy
class of a comparison between the cuts. -/
theorem endpointComparison_of_compress (parallel : Bool)
    (φ : (bigon (P := P) (k := k) parallel false).complex ⟶
      (bigon parallel true).complex) (h : compressEndpoint parallel φ = 𝟙 _) :
    Cx.Homotopic φ (endpointComparison parallel).hom := by
  apply (Cx.LocalHomReduction.ofHEquivs (toCircle parallel false) (toCircle parallel true)).reflect
  change Cx.Homotopic (compressEndpoint parallel φ)
    ((toCircle parallel false).inv ≫
      ((toCircle parallel false).hom ≫ (toCircle parallel true).inv) ≫
      (toCircle parallel true).hom)
  rw [h]
  simpa only [Category.assoc, Category.id_comp] using
    (((toCircle parallel false).inv_hom.comp_left
        ((toCircle parallel true).inv ≫ (toCircle parallel true).hom)).trans
      (by simpa only [Category.id_comp] using (toCircle parallel true).inv_hom)).symm

/-- A cut map compressing to the identity intertwines both signed reference
clips, in the respective directions of time. -/
theorem eventComparison_of_compress (parallel : Bool)
    (φ : (bigon (P := P) (k := k) parallel false).complex ⟶ (bigon parallel true).complex)
    (h : compressEndpoint parallel φ = 𝟙 _) :
    Cx.Homotopic ((down parallel false).map Event.map ≫ φ) ((down parallel true).map Event.map) ∧
      Cx.Homotopic (φ ≫ (up parallel true).map Event.map) ((up parallel false).map Event.map) :=
  let c := endpointComparison_of_compress parallel φ h
  ⟨(c.comp_right ((down parallel false).map Event.map)).trans
      (.of_eq (down_endpointComparison parallel)),
    (c.comp_left ((up parallel true).map Event.map)).trans
      (.of_eq (up_endpointComparison parallel))⟩

end ExoticS4.Gl2.Tangle.MovieMove.MM14
