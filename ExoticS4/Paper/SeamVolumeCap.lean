module

public import ExoticS4.Paper.MarkedSeamVolume
public import ExoticS4.Lib.Strict.RelativeComposition
public import ExoticS4.Paper.DetectionComparison

/-!
# Mark a single cap insertion at the ordinary slot

X 486–490, 665–666, 8162–8173. The slot 0|3 is on polygon 0. Once the
positive-bank pasting moves one cap pair to this slot, a genuine morphism of
endpoint modules transports the insertion through final localization.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SeamVolume

open DGCat

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {M : PolygonData S} {s : Sheets M}

/-- Transport a marked value along an equality of its indexing objects. -/
def atPoint {I : Type*} (V : I → Type*) {p q : I} (h : p = q) (x : V p) : V q :=
  Eq.rec (motive := fun i _ => V i) x h

section Functor

variable {C D : DGCat k} (F : DGFunctor C D) {N : C.RightModule} {N' : D.RightModule}
  (v : N.Hom (F.restrictRight N')) {L : C.LeftModule} {L' : D.LeftModule}
  (w : L.Hom (F.restrictLeft L')) {c : C.Obj} {d : D.Obj} (h : F.obj c = d)

omit [CharZero k] in
/-- A pointed right-module morphism intertwines the two actions (X 8170–8172). -/
theorem move_right (x : (N.obj c).H) (e : (C.Hom c c).H) :
    atPoint (fun b => (N'.obj b).H) h ((v.app c).mapH ((N.act c c).mapH₂ x e)) =
      (N'.act d d).mapH₂ (atPoint (fun b => (N'.obj b).H) h ((v.app c).mapH x))
        (atPoint (fun b => (D.Hom b b).H) h ((F.map c c).mapH e)) :=
  by cases h; exact GComplex.Hom.mapH₂_natural _ _ (v.app c) (F.map c c) (v.app c)
       (fun m a => v.app_actR c c a m) x e

omit [CharZero k] in
/-- A pointed change of both factors transports a length-zero pairing (X 8169–8173). -/
theorem move_pair (x : (N.obj c).H) (y : (L.obj c).H) :
    (F.pushBarTensor v w).mapH ((barPair N L c).mapH₂ x y) =
      (barPair N' L' d).mapH₂
        (atPoint (fun b => (N'.obj b).H) h ((v.app c).mapH x))
        (atPoint (fun b => (L'.obj b).H) h ((w.app c).mapH y)) :=
  by cases h; exact GComplex.Hom.mapH₂_natural _ _ (v.app c) (w.app c) (F.pushBarTensor v w)
       (F.pushBarTensor_pair v w c) x y

end Functor

/-- The positive-bank coefficient of a local cap class under the supplied final
module comparison (X 8169–8172). -/
def capImage (s : Sheets M) (v : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf))
    (x : S.polygonCap.C.H) : (M.Nf.obj M.ptf).H :=
  atPoint (fun b => (M.Nf.obj b).H) s.finalPt_eq ((v.app S.pt).mapH (S.capToN.mapH x))

/-- Locality needed at the source: pushing the pair from the polygon-0 cap to
slot 0|3 pastes the same signed, lifted class, with any cap coefficient in the
hole (X 486–490, 8169–8172). It is a single operator square before localization. -/
def CapSlotMove (s : Sheets M) : Prop :=
  ∀ x, S.capToN.mapH (S.polygonCap.pair.mapH x) =
    (S.N.act S.pt S.pt).mapH₂ (S.capToN.mapH x) (s.sourceSlot 0)

variable (P : Placement s) (v : S.N.Hom (M.vacuumToFinal.restrictRight M.Nf))

include P

/-- The final module morphism preserves the ordinary slot action. Marking the
source move and empty vector suffices for all powers of the very slot tested by
the seam volume (X 8169–8173). Naturality supplies the localized action. -/
theorem cap_powers (move : CapSlotMove s) (empty : capImage s v (S.polygonCap.cls 0) = M.scal 1)
    (j : ℕ) : capImage s v (S.polygonCap.cls j) = M.scal (M.t 0 ^ j) :=
  match j with
  | 0 => empty.trans (congrArg M.scal (pow_zero _).symm)
  | j+1 =>
    have step : capImage s v (S.polygonCap.cls (j+1)) =
        (M.Nf.act M.ptf M.ptf).mapH₂ (capImage s v (S.polygonCap.cls j)) (s.slot 0) :=
      (congrArg (fun z => atPoint (fun b => (M.Nf.obj b).H) s.finalPt_eq ((v.app S.pt).mapH z))
        (move (S.polygonCap.cls j))).trans
          (move_right M.vacuumToFinal v s.finalPt_eq _ (s.sourceSlot 0))
    step.trans ((congrArg (fun z => (M.Nf.act M.ptf M.ptf).mapH₂ z (s.slot 0))
      (cap_powers move empty j)).trans ((P.slots 0 _).trans (congrArg M.scal (pow_succ _ _).symm)))

/-- Follow the ordinary torus filling through the marked vertical comparisons of
the supplied sewing and the actual pushforward of its bar. Its image is t^j
against the same vacuum used in the volume test (X 8162–8173). -/
theorem sewn_cap_powers (w : S.Kmod.Hom (M.vacuumToFinal.restrictLeft M.Kf))
    (move : CapSlotMove s) (empty : capImage s v (S.polygonCap.cls 0) = M.scal 1)
    (page : atPoint (fun b => (M.Kf.obj b).H) s.finalPt_eq
      ((w.app S.pt).mapH ((S.Kmod.obj S.pt).cls S.kO S.kO_closed)) = vacuum M)
    (j : ℕ) :
    (M.vacuumToFinal.pushBarTensor v w).mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair M.Nf M.Kf M.ptf).mapH₂ (M.scal (M.t 0 ^ j)) (vacuum M) :=
  have h := S.toClv_torusClass j
  have raw := (barPair_mapH₂_eq_barClass S.N S.Kmod S.pt (S.torusN_closed j)
    S.kO_closed S.kO_deg).symm
  (congrArg (M.vacuumToFinal.pushBarTensor v w).mapH (h.trans raw)).trans
    ((move_pair M.vacuumToFinal v w s.finalPt_eq _ _).trans
      (congrArg₂ (fun a b => (barPair M.Nf M.Kf M.ptf).mapH₂ a b)
        (cap_powers P v move empty j) page))

omit P

omit [CharZero k] in
/-- Transport a cocycle class along the identification of its marked object. -/
theorem marked_cls {ι : Type} (B : ι → GComplex k) {a b : ι} (h : a = b)
    {x : (B a).V} {y : (B b).V} {hx : (B a).d x = 0} {hy : (B b).d y = 0}
    (mark : HEq x y) : atPoint (fun i => (B i).H) h ((B a).cls x hx) = (B b).cls y hy := by
  cases h
  obtain rfl := eq_of_heq mark
  rfl

omit [CharZero k] in
/-- The pointed left module transports its marked vector without changing its value. -/
theorem elemAt_heq {C : DGCat k} (L : C.LeftModule) {a b : C.Obj}
    (h : a = b) (x : (L.obj b).V) : HEq (L.elemAt h x) x := by cases h; rfl

/-- Apply the cap calculation to the final map in the existing detection
constructor. Its two module maps, point and vacuum normalization supply the
transport on both factors. The single source slide remains the required
geometric coefficient identity (X 8162–8173). -/
theorem final_cap_powers {H : PolygonModule S} {E : PageEstimate H}
    (J : FinalSewingComparison E) {sh : Sheets H.toPolygonData} (marks : Placement sh)
    (move : CapSlotMove sh) (j : ℕ) :
    H.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair H.Nf H.Kf H.ptf).mapH₂ (H.toPolygonData.scal (H.toPolygonData.t 0 ^ j))
        (vacuum H.toPolygonData) := by
  rw [J.fin_eq]
  apply sewn_cap_powers marks J.right J.left move
  · refine Eq.trans ?_ H.scalar_empty
    simp only [capImage, Survival.ProductCap.cls, GComplex.Hom.mapH_cls]
    exact marked_cls H.Nf.obj sh.finalPt_eq (J.right_at_point _)
  · simp only [vacuum, GComplex.Hom.mapH_cls]
    exact marked_cls H.Kf.obj sh.finalPt_eq ((heq_of_eq J.left_unit).trans
      (elemAt_heq H.Kf J.point H.kOf))

end ExoticS4.SeamVolume
