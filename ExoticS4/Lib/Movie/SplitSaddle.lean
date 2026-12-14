/- The four-port merge saddle in a physical split exterior (F l.582–598, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.PlanarSaddle
public import ExoticS4.Lib.Movie.SplitBirth

/-! # A closed merge saddle beside a stationary projected link -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.SplitSaddle

open CategoryTheory Set Gl2.Tangle
open scoped Manifold ContDiff Web

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "B₀" => MorseModel.closedBoundary
local notation "Bₛ" => MorseModel.saddleBoundary
local notation "ιₛ" => (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Fin 2)

variable (L : FramedLink) (p : LinkPole L) (split : Bool)

/-- Keep an open height continuation of the planar saddle, translated into
the half-plane disjoint from the original link (F l.582–598). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  traceOn (MorseModel.PlanarSaddle.orientedContinuation split (b + 3)) (Ioo (-1) 1)

/-- The continued saddle avoids every square and strand of the stationary
exterior (F l.1272–1279). -/
theorem core_separated (b : ℝ) (z : SlabSpace E3) (hz : z ∈ (core split b).carrier) :
    b + 1 < z.2 0 := by
  obtain ⟨hg, ht⟩ := hz
  have hh := ((MorseModel.PlanarSaddle.oriented_mem_iff split (b + 3) z).mp hg).1
  have ht' : -1 < z.1 ∧ z.1 < 1 := ht
  have hd : MorseModel.PlanarSaddle.height (MorseModel.PlanarSaddle.plane (b + 3) z.2) ≤ 1 := by
    rw [← hh]
    cases split <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith [ht'.1, ht'.2]
  have ha := MorseModel.PlanarSaddle.abs_abscissa_lt_two hd
  have hx : -2 < z.2 0 - (b + 3) := (abs_lt.mp ha).1
  linarith

/-- The saddle and the original projected exterior use the same pole
coordinates and keep their full normal equations (F l.1272–1279). -/
def continuation (b : ℝ) : SurfaceData (SlabSpace E3) :=
  (SplitBirth.exterior L p b).attach (core split b)

/-- The physical carrier has precisely the stationary exterior, the placed
four-port square and the two closing arcs at each of the two cuts
(F l.582–598, 1272–1279). -/
theorem continuation_slice (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b)
    (upper : Bool) (z : E3) :
    (MorseModel.cutHeight upper, z) ∈ (continuation L p split b).carrier ↔
      z ∈ (SplitBirth.profile L p).carrier ∨
      (MorseModel.cutHeight upper, z) ∈ MorseModel.PlanarSaddle.orientedPlace split (b + 3) ''
        (MorseModel.saddleSeam upper).carrier ∨
      ∃ i : Fin 2, ∃ q : ℝ, |q| ≤ 1 ∧
        MorseModel.PlanarSaddle.orientedExteriorFrom split (b + 3) i
          (MorseModel.cutHeight upper) q 0 0 =
          (MorseModel.cutHeight upper, z) := by
  have ht : |MorseModel.cutHeight upper| < 1 := by cases upper <;> norm_num [MorseModel.cutHeight]
  rw [continuation, SplitBirth.attach_mem_iff L p b hb _ (core_separated split b)]
  change _ ∨ ((MorseModel.cutHeight upper, z) ∈
    (MorseModel.PlanarSaddle.orientedContinuation split (b + 3)).carrier ∧
      MorseModel.cutHeight upper ∈ Ioo (-1) 1) ↔ _
  have hm : MorseModel.cutHeight upper ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ht
  rw [and_iff_left hm, MorseModel.PlanarSaddle.oriented_slice split (b + 3) ht]
  rfl

/-- The selected pole and every physical vertex square of the spectator
keep their full ordered normal germs (F l.1272–1279). -/
theorem continuation_exterior (b : ℝ) :
    AgreeOn (continuation L p split b) (productTrace (SplitBirth.profile L p) univ)
      (SplitBirth.exterior L p b).outerDomain :=
  TraceExterior.attach_agrees_exterior _ _ (fun z hz =>
    (lt_asymm (show b + 1 < z.2 0 from hz.1) (show z.2 0 < b + 1 from hz.2)).elim)

/-- The saddle's core retains the complete defining map in the right
half-plane of the original projection (F l.1272–1279). -/
theorem continuation_core (b : ℝ) :
    AgreeOn (continuation L p split b) (core split b) (SplitBirth.exterior L p b).innerDomain :=
  SplitBirth.attach_agrees_core L p b (core split b)

/-- The continued saddle and the four-port model have the same normal
offsets wherever the placement lies in the clip half-plane
(F l.1272–1279). -/
theorem continuation_local_normal (b : ℝ) (v : MorseModel.Ambient)
    (hv : |v.2.1.1| + |v.2.1.2| < 4)
    (hp : b + 1 < (MorseModel.PlanarSaddle.orientedPlace split (b + 3) v).2 0) :
    (continuation L p split b).f (MorseModel.PlanarSaddle.orientedPlace split (b + 3) v) =
      MorseModel.normal .saddle v :=
  ((continuation_core L p split b) _ hp).2.trans
    (MorseModel.PlanarSaddle.oriented_normal_place split (b + 3) v hv)

section Film

variable {R k : Type} [CommRing R] {P : Gl2.Pigments R}

/-- The physical closing arcs attach the outgoing `y`-ports to the
incoming `x`-ports with the chosen matching (F l.582–598, 1272–1279). -/
def closingContext : DiagramContext P k (Fin 2) Empty :=
  .close Function.Embedding.ofIsEmpty (.reglue (MorseModel.saddlePairing split) .hole)

/-- The matching that joins the saddle to the two exterior arcs, with the
closed spectator in the first factor (F l.1272–1279). -/
def portGluing : Equiv.Perm (Empty ⊕ Fin 2) :=
  Equiv.sumCongr (Equiv.refl _) (MorseModel.saddlePairing split)

/-- Keep the stationary spectator and close just the four ports of the
saddle with the physical matching (F l.1272–1279). -/
def context (D : Diagram P k Empty) : DiagramContext P k (Fin 2) Empty :=
  .close ιₛ (.reglue (portGluing split) (.right D .hole))

/-- The equivalence relation on components generated by the two physical
closing arcs (F l.582–598). -/
def closingComponents (D : FramedDiagram P k Bₛ) : Setoid (Fin D.decoration.components) :=
  Relation.EqvGen.setoid (fun a b =>
    ∃ i : Fin 2, a = D.decoration.boundaryComponent (.inl i) ∧
      b = D.decoration.boundaryComponent (.inr (MorseModel.saddlePairing split i)))

/-- The two equal matchings close to two circles. Opposite matchings close
to one circle. These are the component labels used by the decoration
(F l.582–598, 1272–1279). -/
theorem closing_component_count (upper : Bool) (n : ℤ) :
    Nat.card (Quotient (closingComponents split (MorseModel.saddleDiagram
      (P := P) (k := k) upper n))) = if upper = split then 2 else 1 := by
  let Q : Setoid (Fin 2) :=
    closingComponents split (MorseModel.saddleDiagram (P := P) (k := k) upper n)
  change Nat.card (Quotient Q) = _
  by_cases h : upper = split
  · subst upper
    have hQ {a b : Fin 2} (hab : Q.r a b) : a = b := by
      induction hab with
      | rel a b hab =>
        obtain ⟨i, ha, hb⟩ := hab
        rw [ha, hb]
        cases split <;> fin_cases i <;> rfl
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    let e : Quotient Q ≃ Fin 2 :=
      { toFun := Quotient.lift id (fun _ _ hab => hQ hab)
        invFun := Quotient.mk Q
        left_inv := fun a => Quotient.inductionOn a (fun _ => rfl)
        right_inv := fun _ => rfl }
    rw [ite_eq_left rfl, Nat.card_congr e, Nat.card_fin]
  · rw [ite_eq_right h]
    have h01 : Q.r (0 : Fin 2) 1 := by
      exact .rel _ _ ⟨0, rfl, by cases split <;> cases upper <;> first | rfl | contradiction⟩
    have hQ (a b : Fin 2) : Q.r a b := by
      fin_cases a <;> fin_cases b
      · exact .refl _
      · exact h01
      · exact .symm _ _ h01
      · exact .refl _
    exact Nat.card_eq_one_iff_exists.mpr
      ⟨Quotient.mk Q 0, fun a => Quotient.inductionOn a (fun b => Quotient.sound (hQ b 0))⟩

/-- The actual stationary spectator has no shared crossings with the closed
saddle. The two closing arcs identify the incident components and have no
blackboard correction of their own (F l.1272–1279). -/
def framedContext (D : FramedDiagram P k B₀) : FramedContext P k Bₛ B₀ where
  algebra := context split D.diagram
  decorate E :=
    let e := Finite.equivFin (Quotient (closingComponents split E))
    let image := fun i : Fin E.decoration.components => e (Quotient.mk _ i)
    { components := D.decoration.components + Nat.card (Quotient (closingComponents split E))
      boundaryComponent := Sum.elim Empty.elim Empty.elim
      boundary_shape := fun _ => Or.inl (fun x => nomatch x)
      overComponent := Fin.addCases
        (fun j => Fin.castAdd _ (D.decoration.overComponent j))
        (fun j => Fin.natAdd _ (image (E.decoration.overComponent j)))
      underComponent := Fin.addCases
        (fun j => Fin.castAdd _ (D.decoration.underComponent j))
        (fun j => Fin.natAdd _ (image (E.decoration.underComponent j)))
      correction := Fin.addCases D.decoration.correction
        (fun j => ∑ i : Fin E.decoration.components, if image i = j then
          E.decoration.correction i else 0) }

/-- The exterior for the closed saddle consists of its two regular closing
arcs and the physical projected spectator (F l.582–598, 1272–1279). -/
inductive Exterior : {C C' : Type} → {B : DiagramBoundary C} →
    {B' : DiagramBoundary C'} → FramedContext P k B B' → Type
  | split {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
      (split : Bool) (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) :
      Exterior (framedContext split (globalFramedDiagram hK hdisj P k))

/-- The actual trace cut by the saddle movie, before restricting the
height (F l.582–598). -/
def Exterior.continued {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    {H : FramedContext P k B B'} : Exterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ split b _ => continuation L p split b

/-- The closed saddle uses the frozen oriented saddle of the Morse vocabulary
(F l.1272–1279). -/
def templates (P : Gl2.Pigments R) (k : Type) : LocalTemplates P k Empty where
  additional _ _ _ _ := Empty
  morse _ _ _ := MorseModel.Core
  exterior := Exterior

/-- The actual decorated word for the oriented saddle in the closing arcs and
the stationary spectator (F l.1272–1279). -/
def film (D : FramedDiagram P k B₀) (ext : Exterior (framedContext split D)) :
    FramedMovie (templates P k)
      ((framedContext split D).plug (MorseModel.saddleDiagram false 0))
      ((framedContext split D).plug (MorseModel.saddleDiagram true ((0 : ℤ) + 1))) :=
  .inContext (framedContext split D) ext (.morse (MorseModel.saddle 0) (MorseModel.Core.band 0))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- With no additional moves in this vocabulary, the evaluator reads the
explicit Morse matrices (F l.1272–1279). -/
def evaluator : (templates P k).SignedEvaluator := fun model => model.model.elim

/-- The movie map is the insertion of the signed saddle in the two closing
arcs and in the exterior spectator (F l.1272–1283). -/
theorem film_rawMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext split D))
    (evaluate : (templates P k).SignedEvaluator) :
    (film split D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluate) =
      (context split D.diagram).map (MorseModel.saddle 0).map := rfl

/-- The outgoing local shift is a shift of the closed complex containing
the spectator and both closing arcs (F l.1276–1280). -/
def targetNormalization (D : Diagram P k Empty) :
    ((context split D).plug (MorseModel.saddleDiagram true ((0 : ℤ) + 1)).diagram).complex ≅
      (FoamCat.shiftCx 1).obj
        ((context split D).plug (MorseModel.saddleDiagram true 0).diagram).complex :=
  Diagram.composeFlatOffsetIso (portGluing split) ιₛ D
    (MorseModel.saddleObject true 0) 1

/-- The normalized signed saddle in the original projection
(F l.1272–1283). -/
def normalizedMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext split D)) :
    ((context split D.diagram).plug (MorseModel.saddleDiagram false 0).diagram).complex ⟶
      (FoamCat.shiftCx 1).obj
        ((context split D.diagram).plug (MorseModel.saddleDiagram true 0).diagram).complex :=
  (film split D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator) ≫
    (targetNormalization split D.diagram).hom

/-- The saddle preserves homological degree and raises quantum degree by one
(F l.1276–1280). -/
theorem normalizedMap_mem (D : FramedDiagram P k B₀) (ext : Exterior (framedContext split D))
    {h q : ℤ} {x : ((context split D.diagram).plug
      (MorseModel.saddleDiagram false 0).diagram).linkComplex.H}
    (hx : x ∈ ((context split D.diagram).plug
      (MorseModel.saddleDiagram false 0).diagram).linkComplex.Hdeg h q) :
    FoamCat.Reduced.mapFromShift Diagram.vacuum 1 (normalizedMap split D ext) x ∈
      ((context split D.diagram).plug (MorseModel.saddleDiagram true 0).diagram).linkComplex.Hdeg h
        (1 + q) :=
  FoamCat.Reduced.mapFromShift_mem _ _ hx

/-- The recut in the stationary factor keeps the saddle ports and their
pairing fixed before and after the critical height (F l.1272–1283). -/
def recut {D E : Diagram P k Empty} (r : MovieTool.Recut D E) (U : Diagram P k (Fin 2)) :
    MovieTool.Recut ((context split D).plug U) ((context split E).plug U) :=
  .inContext (.close ιₛ (.reglue (portGluing split) (.left .hole U))) r

private theorem recut_map {D E : Diagram P k Empty} {U V : Diagram P k (Fin 2)}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) :
    (context split D).map f ≫ (recut split r V).iso.hom =
      (recut split r U).iso.hom ≫ (context split E).map f := by
  let F := Cx.map (FoamCat.reglue (P := P) (k := k) (portGluing split)) ⋙
    Cx.map (FoamCat.reindex ιₛ)
  change F.map (FoamCat.tensor.tensorMap (𝟙 D.complex) f) ≫
      F.map (FoamCat.tensor.tensorMap r.iso.hom (𝟙 _)) =
    F.map (FoamCat.tensor.tensorMap r.iso.hom (𝟙 _)) ≫
      F.map (FoamCat.tensor.tensorMap (𝟙 E.complex) f)
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (DiagramContext.disjoint_naturality r.iso.hom f).symm

set_option maxHeartbeats 800000 in
-- Both dependent maps expand the tensor and the port closure.
private theorem recut_targetNormalization {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    (recut split r (MorseModel.saddleDiagram true ((0 : ℤ) + 1)).diagram).iso.hom ≫
        (targetNormalization split E).hom =
      (targetNormalization split D).hom ≫
        (FoamCat.shiftCx 1).map
          (recut split r (MorseModel.saddleDiagram true 0).diagram).iso.hom := by
  let X := MorseModel.saddleObject (P := P) (k := k) true 0
  have hid (Y : FoamCat P k (Fin 2)) : Cx.singleMap (𝟙 Y) 0 = 𝟙 (Cx.single Y 0) :=
    Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => (Mat_.id_apply_self (Cx.single Y 0).X ()).symm)
  have h := Diagram.composeFlatOffsetIso_naturality (portGluing split) ιₛ
    r.iso.hom (𝟙 X) 1
  rw [show FoamCat.shiftMap 1 (𝟙 X) = 𝟙 (FoamCat.shiftObj X 1) from
    (FoamCat.shiftFunctor P k (Fin 2) 1).map_id X] at h
  let F := Cx.map (FoamCat.reglue (P := P) (k := k) (portGluing split)) ⋙
    Cx.map (FoamCat.reindex ιₛ)
  change F.map (FoamCat.tensor.tensorMap r.iso.hom
      (Cx.singleMap (𝟙 (FoamCat.shiftObj X 1)) 0)) ≫ (targetNormalization split E).hom =
    (targetNormalization split D).hom ≫
      (FoamCat.shiftCx 1).map
        (F.map (FoamCat.tensor.tensorMap r.iso.hom (Cx.singleMap (𝟙 X) 0))) at h
  rw [hid, hid] at h
  exact h

/-- Plugging the signed saddle and shifting its target commute with the
recut in the stationary factor (F l.1272–1283). -/
theorem recut_naturality {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    (context split D).map (MorseModel.saddle 0).map ≫ (targetNormalization split D).hom ≫
        (FoamCat.shiftCx 1).map (recut split r (MorseModel.saddleDiagram true 0).diagram).iso.hom =
      (recut split r (MorseModel.saddleDiagram false 0).diagram).iso.hom ≫
        (context split E).map (MorseModel.saddle 0).map ≫ (targetNormalization split E).hom := by
  rw [← recut_targetNormalization split r, ← Category.assoc, recut_map, Category.assoc]

private theorem saddle_map_val (σ τ : Fin 2 → Bool) :
    ((MorseModel.saddle (P := P) (k := k) 0).map.f () ()).val σ τ =
      (MorseModel.saddleObject (P := P) (k := k) false 0).web.saddleMat P
        (0 : Fin 2) (1 : Fin 2) σ τ := by
  let X := MorseModel.saddleObject (P := P) (k := k) false 0
  let Y (W : Web (Fin 2) (Fin 2)) : FoamCat P k (Fin 2) := ⟨Fin 2, W, (0 : ℤ) + 1⟩
  let mk (W : Web (Fin 2) (Fin 2)) (h : (X.surgery (0 : Fin 2) (1 : Fin 2)).web = W) :
      Morse (.flat X) (.flat (Y W)) :=
    Eq.ndrec (motive := fun Z => Morse (.flat X) (.flat Z))
      (.saddle X (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide)) (congrArg Y h)
  have hv (W : Web (Fin 2) (Fin 2)) (h : (X.surgery (0 : Fin 2) (1 : Fin 2)).web = W) :
      ((mk W h).map.f () ()).val σ τ = X.web.saddleMat P (0 : Fin 2) (1 : Fin 2) σ τ := by
    subst W
    rfl
  have hw : (X.surgery (0 : Fin 2) (1 : Fin 2)).web =
      (MorseModel.saddleObject (P := P) (k := k) true 1).web :=
    Web.ext (Equiv.swap_swap _ _) rfl
  have hm : (MorseModel.saddle (P := P) (k := k) 0) = mk _ hw := by
    unfold MorseModel.saddle mk
    rfl
  exact hm ▸ hv _ hw

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Closing the two exterior arcs gives two circles at one cut and one
circle at the other, indexed by the original two local arcs
(F l.582–598, 1272–1279). -/
theorem closing_next (upper : Bool) (n : ℤ) (i : Fin 2) :
    (((MorseModel.saddleObject (P := P) (k := k) upper n).web.reglue
        (MorseModel.saddlePairing split)).reindex
      (Function.Embedding.ofIsEmpty : Empty ↪ Fin 2)).next i =
        MorseModel.saddlePairing (upper == split) i := by
  let W := (MorseModel.saddleObject (P := P) (k := k) upper n).web
  change (W.reglue (MorseModel.saddlePairing split)).next (W.out i) = _
  rw [Web.reglue_next_out]
  cases upper <;> cases split <;> first | rfl | exact Equiv.swap_apply_self _ _ _

/-- In the actual closed saddle, the coefficient is the pigment weight
when all incident sheets have the same pigment.
Every other entry vanishes (F l.1272–1279). -/
theorem saddle_coefficient (σ τ : Fin 2 → Bool) :
    (((closingContext split).map (MorseModel.saddle (P := P) (k := k) 0).map).f () ()).val σ τ =
      if σ = τ ∧ σ 0 = σ 1 then (P.r (σ 0) : R) else 0 := by
  let W := (MorseModel.saddleObject (P := P) (k := k) false 0).web
  let V := (W.reglue (MorseModel.saddlePairing split)).reindex
    (Function.Embedding.ofIsEmpty : Empty ↪ Fin 2)
  change ((V.proj : Matrix _ _ R) ⬝ ((MorseModel.saddle (P := P) (k := k) 0).map.f () ()).val)
    σ τ = _
  have hV (h : σ 0 = σ 1) : V.Adm σ := by
    intro j _
    rw [show V.next j = MorseModel.saddlePairing (false == split) j from
      closing_next split false 0 j]
    cases split
    · rfl
    · exact Web.apply_swap_of_eq h j
  have hW : W.Adm σ := fun j hj => (hj ⟨j, rfl⟩).elim
  calc
    _ = Web.chi (V.Adm σ) *
        ((MorseModel.saddle (P := P) (k := k) 0).map.f () ()).val σ τ :=
      Matrix.diagonal_mul _ _ _ _
    _ = _ := by
      rw [saddle_map_val]
      change Web.chi (V.Adm σ) *
        (Matrix.diagonal (fun a : Fin 2 → Bool =>
          Web.chi (W.Adm a ∧ a 0 = a 1) * (P.r (a 0) : R))) σ τ = _
      by_cases he : σ = τ
      · subst τ
        rw [Matrix.diagonal_apply_eq]
        by_cases hc : σ 0 = σ 1
        · simp [hW, hV hc, hc, Web.chi]
        · simp [hc, Web.chi]
      · rw [Matrix.diagonal_apply_ne _ he]
        simp [he]

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.SplitSaddle
