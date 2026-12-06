/- Signed overlap for MM9 (Bar–Natan Fig. 12, F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.MM9Endpoints
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso

/-! The two cuts of the same three-crossing level, with the Koszul sign of the
transposition of the two negative crossings. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM9

open CategoryTheory Equiv
open ExoticS4.Movie.MM9Endpoints (Site)
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Arc labels in the local tensor order: positive, paired negative, spectator. -/
abbrev OverlapArcs := (Bool ⊕ Bool) ⊕ Bool

/-- Vertex labels in the same tensor order as the arc labels. -/
abbrev OverlapVertex := (Bool × Bool) × Bool

/-- Exchanging the two negative crossings keeps the positive resolution. -/
def overlapVertex : OverlapVertex ≃ OverlapVertex where
  toFun v := ((v.1.1, v.2), v.1.2)
  invFun v := ((v.1.1, v.2), v.1.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- The same six physical outgoing tabs, read from the left cut to the right cut.
The positive crossing and the right negative crossing reverse their tab names. -/
def overlapLabels : OverlapArcs ≃ OverlapArcs where
  toFun
    | .inl (.inl b) => .inl (.inl (!b))
    | .inl (.inr b) => .inr b
    | .inr b => .inl (.inr (!b))
  invFun
    | .inl (.inl b) => .inl (.inl (!b))
    | .inl (.inr b) => .inr (!b)
    | .inr b => .inl (.inr b)
  left_inv := by rintro (((_ | _) | (_ | _)) | (_ | _)) <;> rfl
  right_inv := by rintro (((_ | _) | (_ | _)) | (_ | _)) <;> rfl

/-- Crossing position, sheet, and incoming/outgoing blue arrow of a tab.
The middle position is `none`. The spectator uses the fixed left tab chart. -/
def overlapTab (site : Site) (outgoing : Bool) :
    OverlapArcs → Option Site × (Bool × Bool)
  | .inl (.inl b) =>
      (none, site.tab true (if outgoing then .inl b else .inr b))
  | .inl (.inr b) =>
      (some site, site.tab false (if outgoing then .inl b else .inr b))
  | .inr b =>
      (some (if site = .left then .right else .left),
        Site.left.tab false (if outgoing then .inl b else .inr b))

/-- The relabelling matches actual oriented tabs at both sides of each arc. -/
theorem overlap_tabs (outgoing : Bool) (u : OverlapArcs) :
    overlapTab .left outgoing u = overlapTab .right outgoing (overlapLabels u) := by
  rcases u with (((_ | _) | (_ | _)) | (_ | _)) <;> cases outgoing <;> rfl

/-- The cube transposition acts by minus one precisely at the two odd factors. -/
def overlapOdd (v : OverlapVertex) : Bool := v.1.2 && v.2

/-- The two regular middle web presentations before final exterior closure. -/
def overlapOpenWeb (v : OverlapVertex) : Web (Bool ⊕ Bool) OverlapArcs :=
  (Web.bigonResolution (!v.1.1) (!v.1.2)).tensor (Web.smoothing (!v.2))

/-- The finite middle web before including its grading. -/
def overlapWeb (site : Site) (v : OverlapVertex) : Web Bool OverlapArcs :=
  ((overlapOpenWeb v).reglue
    (swap (.inl false) (.inr site.joinedSpectator))).reindex site.retainedCut

/-- A normalized term with the six arc labels made explicit. -/
def overlapSlot (site : Site) (v : OverlapVertex) : FoamCat P k Bool :=
  ⟨OverlapArcs, overlapWeb site v, (if v.1.1 then 0 else -1) +
    (if v.1.2 then 1 else 0) + (if v.2 then 1 else 0)⟩

/-- Recover each actual cube vertex from its finite web and conventional shifts. -/
theorem overlap_obj (site : Site) (v : OverlapVertex) :
    (site.expanded (P := P) (k := k)).complex.X.X v =
      overlapSlot site v := by
  rcases v with ⟨⟨i, j⟩, l⟩
  change (FoamCat.reindex site.retainedCut).obj
      ((FoamCat.reglue (swap (.inl false) (.inr site.joinedSpectator))).obj
        (FoamCat.tensorObj (FoamCat.RII.parallelCx.X.X (i, j))
          (((FoamCat.swapArcs (P := P) (k := k)).negCrossing Bool.false_ne_true).X.X l))) = _
  rw [FoamCat.parallel_resolution_obj]
  cases i <;> cases j <;> cases l <;>
    simp [overlapSlot, overlapWeb, overlapOpenWeb, FoamCat.reindex, FoamCat.reglue,
    FoamCat.tensorObj, FoamCat.swapArcs, FoamCat.negCrossing, Cx.twoTerm, Cx.twoTermX,
    FoamCat.surgery, Web.surgery, Web.smoothing, cond, Equiv.swap_mul_self]

private def joinArcs (site : Site) : Perm OverlapArcs :=
  swap (.inl (.inl true)) (.inr site.joinedSpectator)

private theorem openOut (v : OverlapVertex) (b : Bool ⊕ Bool) :
    (overlapOpenWeb v).out b =
      b.elim (fun c => .inl (FoamCat.bigonEmb c)) Sum.inr := by
  rcases b with ((_ | _) | _) <;> rfl

private theorem joinArcs_eq (site : Site) (v : OverlapVertex) :
    (swap (.inl false) (.inr site.joinedSpectator)).viaEmbedding (overlapOpenWeb v).out =
      joinArcs site := by
  have out (b : Bool ⊕ Bool) :
      ((swap (.inl false) (.inr site.joinedSpectator)).viaEmbedding (overlapOpenWeb v).out)
        ((overlapOpenWeb v).out b) =
      (overlapOpenWeb v).out ((swap (.inl false) (.inr site.joinedSpectator)) b) :=
    Perm.viaEmbedding_apply _ _ _
  have notOut (p : OverlapArcs) (hp : p ∉ Set.range (overlapOpenWeb v).out) :
      ((swap (.inl false) (.inr site.joinedSpectator)).viaEmbedding (overlapOpenWeb v).out)
        p = p := Perm.viaEmbedding_apply_of_notMem _ _ _ hp
  apply Equiv.ext
  rintro (((_ | _) | (_ | _)) | (_ | _))
  · rw [notOut _ (by simp [Set.mem_range, openOut, Sum.exists, FoamCat.bigonEmb])]
    cases site <;> rfl
  · rw [← show (overlapOpenWeb v).out (.inl false) = .inl (.inl true) from rfl, out]
    cases site <;> rfl
  · rw [notOut _ (by simp [Set.mem_range, openOut, Sum.exists, FoamCat.bigonEmb])]
    cases site <;> rfl
  · rw [← show (overlapOpenWeb v).out (.inl true) = .inl (.inr true) from rfl, out]
    cases site <;> rfl
  · rw [← show (overlapOpenWeb v).out (.inr false) = .inr false from rfl, out]
    cases site <;> rfl
  · rw [← show (overlapOpenWeb v).out (.inr true) = .inr true from rfl, out]
    cases site <;> rfl

/-- Successors in the actual six-arc web with the exterior joined. -/
private theorem overlap_next (site : Site) (v : OverlapVertex) (u : OverlapArcs) :
    (overlapWeb site v).next u = (overlapOpenWeb v).next (joinArcs site u) := by
  simp only [overlapWeb, Web.reindex_next, Web.reglue, Equiv.Perm.mul_apply, joinArcs_eq]

/-- Relabelling the six physical arcs preserves every resolved join and both ends. -/
theorem overlap_web (v : OverlapVertex) :
    (overlapWeb .left v).relabel overlapLabels = overlapWeb .right (overlapVertex v) := by
  apply Web.ext
  · apply Equiv.ext
    rcases v with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩
    all_goals rintro (((_ | _) | (_ | _)) | (_ | _))
    all_goals simp [Web.relabel, overlap_next, overlapOpenWeb, Web.tensor,
      Web.bigonResolution_next, Web.smoothing, overlapLabels, overlapVertex,
      joinArcs, Site.joinedSpectator, swap_apply_def]
  · apply Function.Embedding.ext
    rintro (_ | _) <;> rfl

/-- The transposition preserves the homological degree on the actual cubes. -/
theorem overlap_degree (v : OverlapVertex) :
    (Site.right.expanded (P := P) (k := k)).complex.deg (overlapVertex v) =
      (Site.left.expanded (P := P) (k := k)).complex.deg v := by
  rcases v with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩ <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The two quantum shifts also agree across the relabelling. -/
theorem overlap_relabel_slot (v : OverlapVertex) :
    (overlapSlot (P := P) (k := k) .left v).relabel overlapLabels =
      overlapSlot .right (overlapVertex v) := by
  change (⟨OverlapArcs, (overlapWeb .left v).relabel overlapLabels, _⟩ :
    FoamCat P k Bool) = ⟨OverlapArcs, overlapWeb .right (overlapVertex v), _⟩
  rw [overlap_web]
  rcases v with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩ <;> rfl

/-- The unsigned geometric vertex recut induced by the six physical tabs. -/
def overlapTerm (v : OverlapVertex) : FoamCat.WebRecut
    (overlapSlot (P := P) (k := k) .left v) (overlapSlot .right (overlapVertex v)) :=
  (FoamCat.WebRecut.relabel _ overlapLabels).then
    (FoamCat.WebRecut.identify (overlap_relabel_slot v))

/-- The signed relabelling between the explicit six-arc terms. -/
def signedSlot (v : OverlapVertex) :
    overlapSlot (P := P) (k := k) .left v ≅ overlapSlot .right (overlapVertex v) :=
  let e := (overlapTerm (P := P) (k := k) v).iso
  if overlapOdd v then
    { hom := -e.hom
      inv := -e.inv
      hom_inv_id := by simp
      inv_hom_id := by simp }
  else e

/-- The actual finite relabelling, multiplied by the Koszul sign of the two
negative factors. The inverse has the same sign. -/
def overlapBlock (v : OverlapVertex) :
    ((Site.left.expanded (P := P) (k := k)).complex.X.X v) ≅
    ((Site.right.expanded (P := P) (k := k)).complex.X.X (overlapVertex v)) :=
  eqToIso (overlap_obj .left v) ≪≫ signedSlot v ≪≫
    (eqToIso (overlap_obj .right (overlapVertex v))).symm

private theorem eqFoam_val {X Y : FoamCat P k Bool} (h : X = Y)
    (σ : X.E → Bool) (τ : Y.E → Bool) :
    (eqToHom h).val σ τ = X.web.proj σ (τ ∘ cast (congrArg FoamCat.E h)) := by
  cases h
  rfl

private theorem overlapTerm_val (v : OverlapVertex) :
    (overlapTerm (P := P) (k := k) v).iso.hom.val =
      (overlapWeb .left v).relabelMat overlapLabels := by
  let e := (overlapSlot (P := P) (k := k) .left v).relabelIso overlapLabels
  have h : (eqToHom (overlap_relabel_slot (P := P) (k := k) v)).val =
      ((overlapWeb .left v).relabel overlapLabels).proj :=
    funext fun σ => funext fun τ => eqFoam_val _ σ τ
  change (e.hom ≫ eqToHom (overlap_relabel_slot v)).val = _
  rw [FoamCat.comp_val, h]
  exact e.hom.property.supported.mul_proj

private theorem signedSlot_val (v : OverlapVertex) :
    (signedSlot (P := P) (k := k) v).hom.val =
      (if overlapOdd v then -(overlapWeb .left v).relabelMat overlapLabels
        else (overlapWeb .left v).relabelMat overlapLabels) := by
  cases h : overlapOdd v <;> simp [signedSlot, h, overlapTerm_val]

/-- Convert odd parity to the sign of a homogeneous factor. -/
def parity (b : Bool) : ℤ := if b then -1 else 1

/-- The tensor differential sign, with zero recording absent edges. -/
def changeSign (v w : OverlapVertex) : ℤ :=
  if !v.1.1 && w.1.1 && (v.1.2 == w.1.2) && (v.2 == w.2) then 1
  else if (v.1.1 == w.1.1) && !v.1.2 && w.1.2 && (v.2 == w.2) then parity (!v.1.1)
  else if (v.1.1 == w.1.1) && (v.1.2 == w.1.2) && !v.2 && w.2 then
    parity ((!v.1.1) != v.1.2)
  else 0

/-- All the signs of the two tensor differentials agree after conjugation.
In particular this checks the edges incident to the pair of odd factors. -/
theorem overlap_koszul (v w : OverlapVertex) :
    changeSign v w * parity (overlapOdd w) =
      parity (overlapOdd v) * changeSign (overlapVertex v) (overlapVertex w) := by
  rcases v with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩
  all_goals rcases w with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩ <;> decide

private def changeArcs (v w : OverlapVertex) (b : Bool) : OverlapArcs :=
  if v.1.1 != w.1.1 then .inl (.inl b)
  else if v.1.2 != w.1.2 then .inl (.inr b)
  else .inr b

private def edgeScalar (site : Site) (v w : OverlapVertex) (σ : OverlapArcs → Bool) : R :=
  (changeSign v w : R) *
    Web.chi ((overlapWeb site v).Adm σ ∧ σ (changeArcs v w false) = σ (changeArcs v w true)) *
    (P.r (σ (changeArcs v w false)) : R)

private def edgeMatrix (site : Site) (v w : OverlapVertex) :
    Matrix (OverlapArcs → Bool) (OverlapArcs → Bool) R :=
  Matrix.diagonal fun σ =>
    (changeSign v w : R) *
      Web.chi ((overlapWeb site v).Adm σ ∧ σ (changeArcs v w false) = σ (changeArcs v w true)) *
      (P.r (σ (changeArcs v w false)) : R)

omit [Invertible (2 : R)] in
private theorem edgeMatrix_diagonal (site : Site) (v w : OverlapVertex) :
    edgeMatrix (P := P) site v w = Matrix.diagonal (edgeScalar (P := P) site v w) := rfl

private theorem expandedArcs (site : Site) (v : OverlapVertex) :
    ((site.expanded (P := P) (k := k)).complex.X.X v).E = OverlapArcs :=
  congrArg FoamCat.E (overlap_obj site v)

private def differentialEntry (site : Site) (v w : OverlapVertex)
    (σ τ : OverlapArcs → Bool) : R :=
  ((site.expanded (P := P) (k := k)).complex.d v w).val
    (σ ∘ cast (expandedArcs site v)) (τ ∘ cast (expandedArcs site w))

private theorem overlap_partialAdm (site : Site) (v : OverlapVertex) (σ : OverlapArcs → Bool)
    (h : (overlapWeb site v).Adm σ) :
    (Web.bigonResolution (!v.1.1) (!v.1.2)).Adm (σ ∘ Sum.inl) := by
  rw [Web.bigonResolution_adm]
  have hP : (.inl (.inl false) : OverlapArcs) ∉ Set.range (overlapWeb site v).out := by
    rintro ⟨(_ | _), h⟩ <;> cases site <;> cases h
  have hB : (.inl (.inr false) : OverlapArcs) ∉ Set.range (overlapWeb site v).out := by
    rintro ⟨(_ | _), h⟩ <;> cases site <;> cases h
  have h₀ := h _ hP
  have h₁ := h _ hB
  cases site <;> simp [overlap_next, overlapOpenWeb, joinArcs, Site.joinedSpectator,
    swap_apply_def, Web.tensor, Web.bigonResolution_next] at h₀ h₁
  all_goals simpa only [Bool.not_not, Function.comp_apply] using And.intro h₀ h₁

private abbrev spectatorCrossing : Cx (FoamCat P k Bool) :=
  FoamCat.swapArcs.negCrossing Bool.false_ne_true

private theorem overlap_d_apply (site : Site) (v w : OverlapVertex) :
    (site.expanded (P := P) (k := k)).complex.d v w =
      (FoamCat.reindex site.retainedCut).map
        ((FoamCat.reglue (swap (.inl false) (.inr site.joinedSpectator))).map
          ((FoamCat.tensor.tensor FoamCat.RII.parallelCx spectatorCrossing).d v w)) :=
  rfl

private theorem overlap_d_pair (site : Site) (v w : Bool × Bool) (l : Bool) :
    (site.expanded (P := P) (k := k)).complex.d (v, l) (w, l) =
      (FoamCat.reindex site.retainedCut).map
        ((FoamCat.reglue (swap (.inl false) (.inr site.joinedSpectator))).map
          (FoamCat.tensor.map (FoamCat.RII.parallelCx.d v w)
            (𝟙 (spectatorCrossing.X.X l)))) := by
  have hs : (spectatorCrossing (P := P) (k := k)).d l l = 0 := by cases l <;> rfl
  erw [overlap_d_apply, FoamCat.RII.tensor_d_apply]
  simp only [hs, Pairing.map_zero_right, add_zero, Mat_.id_apply_self]

private theorem overlap_d_spectator (site : Site) (v : Bool × Bool) :
    (site.expanded (P := P) (k := k)).complex.d (v, false) (v, true) =
      (FoamCat.reindex site.retainedCut).map
        ((FoamCat.reglue (swap (.inl false) (.inr site.joinedSpectator))).map
          (FoamCat.tensor.map (FoamCat.RII.parallelCx.sgn v v)
            ((spectatorCrossing (P := P) (k := k)).d false true))) := by
  erw [overlap_d_apply, FoamCat.RII.tensor_d_apply]
  simp only [Mat_.id_apply_of_ne (spectatorCrossing (P := P) (k := k)).X false true
    Bool.false_ne_true, Pairing.map_zero_right, zero_add]

private theorem overlap_d_crossed (site : Site) (v w : Bool × Bool) (l t : Bool)
    (hl : l ≠ t) (hv : v ≠ w ∨ l = true) :
    (site.expanded (P := P) (k := k)).complex.d (v, l) (w, t) = 0 := by
  erw [overlap_d_apply, FoamCat.RII.tensor_d_apply]
  rcases hv with hv | rfl
  · rw [Mat_.id_apply_of_ne (spectatorCrossing (P := P) (k := k)).X l t hl,
      Cx.sgn, Mat_.id_apply_of_ne (FoamCat.RII.parallelCx (P := P) (k := k)).X v w hv]
    simp [Pairing.map_zero_left, Pairing.map_zero_right]
  · have hs : (spectatorCrossing (P := P) (k := k)).d true t = 0 := by cases t <;> rfl
    rw [hs, Mat_.id_apply_of_ne (spectatorCrossing (P := P) (k := k)).X true t hl]
    simp [Pairing.map_zero_right]

private theorem pair_d_zero (v w : Bool × Bool)
    (h : FoamCat.RII.Parallel.cubeDegree w ≠ FoamCat.RII.Parallel.cubeDegree v + 1) :
    (FoamCat.RII.parallelCx (P := P) (k := k)).d v w = 0 := by
  by_contra hh
  exact h ((FoamCat.RII.parallelCx (P := P) (k := k)).d_deg v w hh)

private theorem overlap_d_zero (site : Site) (v w : OverlapVertex)
    (h : changeSign v w = 0) :
    (site.expanded (P := P) (k := k)).complex.d v w = 0 := by
  rcases v with ⟨v, l⟩
  rcases w with ⟨w, t⟩
  by_cases hl : l = t
  · subst t
    have hd : FoamCat.RII.Parallel.cubeDegree w ≠ FoamCat.RII.Parallel.cubeDegree v + 1 := by
      rcases v with ⟨(_ | _), (_ | _)⟩
      all_goals rcases w with ⟨(_ | _), (_ | _)⟩ <;> cases l <;>
        norm_num [changeSign, parity] at h <;>
        norm_num [FoamCat.RII.Parallel.cubeDegree]
    rw [overlap_d_pair, pair_d_zero _ _ hd]
    simp [Pairing.map_zero_left]
  · apply overlap_d_crossed _ _ _ _ _ hl
    rcases eq_or_ne v w with rfl | hn
    · right
      rcases v with ⟨(_ | _), (_ | _)⟩
      all_goals cases l <;> cases t <;> simp_all [changeSign, parity]
    · exact Or.inl hn

private theorem pair_deg (v : Bool × Bool) :
    (FoamCat.RII.parallelCx (P := P) (k := k)).deg v =
      FoamCat.RII.Parallel.cubeDegree v := rfl

private theorem spectator_obj (l : Bool) :
    (spectatorCrossing (P := P) (k := k)).X.X l =
      ⟨Bool, Web.smoothing (!l), if l then 1 else 0⟩ := by
  cases l <;> simp [spectatorCrossing, FoamCat.negCrossing, Cx.twoTerm, Cx.twoTermX,
    FoamCat.swapArcs, FoamCat.surgery, Web.smoothing, Web.surgery,
    Equiv.swap_mul_self]

private def projectedOn {E : Type} (X : FoamCat P k Bool) (h : X.E = E) :
    Matrix (E → Bool) (E → Bool) R :=
  fun σ τ => X.web.proj (σ ∘ cast h) (τ ∘ cast h)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem projectedOn_eq {X Y : FoamCat P k Bool} (h : X = Y) :
    projectedOn X (congrArg FoamCat.E h) = Y.web.proj := by
  cases h
  rfl

private def overlapProj (site : Site) (v : OverlapVertex) :
    Matrix (OverlapArcs → Bool) (OverlapArcs → Bool) R :=
  projectedOn ((site.expanded (P := P) (k := k)).complex.X.X v) (expandedArcs site v)

private theorem overlapProj_eq (site : Site) (v : OverlapVertex) :
    overlapProj (P := P) (k := k) site v = (overlapWeb site v).proj :=
  projectedOn_eq (overlap_obj site v)

private def spectatorProj (l : Bool) : Matrix (Bool → Bool) (Bool → Bool) R :=
  projectedOn ((spectatorCrossing (P := P) (k := k)).X.X l)
    (congrArg FoamCat.E (spectator_obj l))

private theorem spectatorProj_eq (l : Bool) :
    spectatorProj (P := P) (k := k) l = (Web.smoothing (!l)).proj :=
  projectedOn_eq (spectator_obj l)

private theorem pairArcType (v : Bool × Bool) :
    ((FoamCat.RII.parallelCx (P := P) (k := k)).X.X v).E = (Bool ⊕ Bool) :=
  congrArg FoamCat.E (FoamCat.parallel_resolution_obj v.1 v.2)

private def pairSgn (v : Bool × Bool) : Matrix (Bool ⊕ Bool → Bool) (Bool ⊕ Bool → Bool) R :=
  fun σ τ => ((FoamCat.RII.parallelCx (P := P) (k := k)).sgn v v).val
    (σ ∘ cast (pairArcType v)) (τ ∘ cast (pairArcType v))

private theorem pairSgn_eq (v : Bool × Bool) :
    pairSgn (P := P) (k := k) v =
      (FoamCat.RII.Parallel.cubeDegree v).negOnePow • (Web.bigonResolution (!v.1) (!v.2)).proj := by
  unfold pairSgn
  rw [Cx.sgn, Mat_.id_apply_self, pair_deg]
  funext σ τ
  change ((FoamCat.RII.Parallel.cubeDegree v).negOnePow : ℤ) •
    projectedOn ((FoamCat.RII.parallelCx (P := P) (k := k)).X.X v) (pairArcType v) σ τ = _
  rw [show projectedOn ((FoamCat.RII.parallelCx (P := P) (k := k)).X.X v)
    (pairArcType v) = (Web.bigonResolution (!v.1) (!v.2)).proj from
      projectedOn_eq (FoamCat.parallel_resolution_obj v.1 v.2)]
  rfl

-- Normalize the dependent arc types of the twelve nonzero blocks and their projections.
set_option maxHeartbeats 8000000 in
/-- The actual signed differential is the local saddle with the retained-web
admissibility projector. The twelve changing edges are the four parallel bigon
edges at each spectator state and the four spectator saddles. -/
private theorem differentialEntry_eq (site : Site) (v w : OverlapVertex) :
    differentialEntry (P := P) (k := k) site v w = edgeMatrix (P := P) site v w := by
  funext σ τ
  by_cases h : changeSign v w = 0
  · unfold differentialEntry
    rw [overlap_d_zero _ _ _ h]
    simp [edgeMatrix, h]
  have hp (v : OverlapVertex) (hσ : (overlapWeb site v).Adm σ) :=
    overlap_partialAdm site v σ hσ
  simp only [Web.bigonResolution_adm, Function.comp_apply] at hp
  have hs (b : Bool) : (Web.smoothing b).Adm (σ ∘ Sum.inr) := by
    simp [Web.Adm, Web.smoothing]
  rcases v with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩
  all_goals rcases w with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩
  all_goals try solve | (exfalso; apply h; decide)
  all_goals unfold differentialEntry
  case' false.false.false.false.false.true =>
    erw [overlap_d_spectator]
    change (overlapProj (P := P) (k := k) site ((false, false), false) ⬝
      Web.tmul (pairSgn (P := P) (k := k) (false, false))
        ((Web.smoothing true).saddleMat P false true)) σ τ = _
  case' false.false.false.false.true.false =>
    erw [overlap_d_pair]
    change (overlapProj (P := P) (k := k) site ((false, false), false) ⬝
      Web.tmul (FoamCat.RII.edgePA (P := P) (k := k)).val
        (spectatorProj (P := P) (k := k) false)) σ τ = _
  case' false.false.false.true.false.false =>
    erw [overlap_d_pair]
    change (overlapProj (P := P) (k := k) site ((false, false), false) ⬝
      Web.tmul (FoamCat.RII.edgePB (P := P) (k := k)).val
        (spectatorProj (P := P) (k := k) false)) σ τ = _
  case' false.false.true.false.true.true =>
    erw [overlap_d_pair]
    change (overlapProj (P := P) (k := k) site ((false, false), true) ⬝
      Web.tmul (FoamCat.RII.edgePA (P := P) (k := k)).val
        (spectatorProj (P := P) (k := k) true)) σ τ = _
  case' false.false.true.true.false.true =>
    erw [overlap_d_pair]
    change (overlapProj (P := P) (k := k) site ((false, false), true) ⬝
      Web.tmul (FoamCat.RII.edgePB (P := P) (k := k)).val
        (spectatorProj (P := P) (k := k) true)) σ τ = _
  case' false.true.false.false.true.true =>
    erw [overlap_d_spectator]
    change (overlapProj (P := P) (k := k) site ((false, true), false) ⬝
      Web.tmul (pairSgn (P := P) (k := k) (false, true))
        ((Web.smoothing true).saddleMat P false true)) σ τ = _
  case' false.true.false.true.true.false =>
    erw [overlap_d_pair]
    change (overlapProj (P := P) (k := k) site ((false, true), false) ⬝
      Web.tmul (FoamCat.RII.edgePC (P := P) (k := k)).val
        (spectatorProj (P := P) (k := k) false)) σ τ = _
  case' false.true.true.true.true.true =>
    erw [overlap_d_pair]
    change (overlapProj (P := P) (k := k) site ((false, true), true) ⬝
      Web.tmul (FoamCat.RII.edgePC (P := P) (k := k)).val
        (spectatorProj (P := P) (k := k) true)) σ τ = _
  case' true.false.false.true.false.true =>
    erw [overlap_d_spectator]
    change (overlapProj (P := P) (k := k) site ((true, false), false) ⬝
      Web.tmul (pairSgn (P := P) (k := k) (true, false))
        ((Web.smoothing true).saddleMat P false true)) σ τ = _
  case' true.false.false.true.true.false =>
    erw [overlap_d_pair]
    change (overlapProj (P := P) (k := k) site ((true, false), false) ⬝
      Web.tmul (FoamCat.RII.edgePD (P := P) (k := k)).val
        (spectatorProj (P := P) (k := k) false)) σ τ = _
  case' true.false.true.true.true.true =>
    erw [overlap_d_pair]
    change (overlapProj (P := P) (k := k) site ((true, false), true) ⬝
      Web.tmul (FoamCat.RII.edgePD (P := P) (k := k)).val
        (spectatorProj (P := P) (k := k) true)) σ τ = _
  case' true.true.false.true.true.true =>
    erw [overlap_d_spectator]
    change (overlapProj (P := P) (k := k) site ((true, true), false) ⬝
      Web.tmul (pairSgn (P := P) (k := k) (true, true))
        ((Web.smoothing true).saddleMat P false true)) σ τ = _
  all_goals simp only [overlapProj_eq, spectatorProj_eq, pairSgn_eq,
    FoamCat.RII.Parallel.cubeDegree,
    Bool.cond_false, Bool.cond_true, zero_add, add_zero, neg_add_cancel,
    Int.negOnePow_neg, Int.negOnePow_one, Int.negOnePow_zero, Units.smul_def,
    Units.val_neg, Units.val_one, neg_one_smul, one_smul, FoamCat.RII.edgePA_val,
    FoamCat.RII.edgePB_val,
    FoamCat.RII.edgePC_val, FoamCat.RII.edgePD_val, FoamCat.RII.edgeA_val, FoamCat.RII.edgeB_val,
    FoamCat.RII.edgeC_val, FoamCat.RII.edgeD_val, neg_neg,
    Matrix.diagonal_transpose, Matrix.diagonal_neg, Web.proj, Web.saddleMat,
    FoamCat.RII.tmul_diagonal, Matrix.diagonal_mul_diagonal, edgeMatrix]
  all_goals by_cases hστ : σ = τ
  all_goals try solve | simp [hστ]
  all_goals subst τ
  all_goals simp only [Matrix.diagonal_apply_eq]
  all_goals simp [Web.chi, Web.bigonResolution_adm, hs, changeArcs, changeSign, parity]
  all_goals split_ifs <;> first | rfl | grind

private def transportedD (site : Site) (v w : OverlapVertex) :
    overlapSlot (P := P) (k := k) site v ⟶ overlapSlot site w :=
  eqToHom (overlap_obj site v).symm ≫
    ((site.expanded (P := P) (k := k)).complex.d v w) ≫ eqToHom (overlap_obj site w)

private theorem transport_val {X Y X' Y' : FoamCat P k Bool} (hX : X = X') (hY : Y = Y')
    (f : X ⟶ Y) (σ : X'.E → Bool) (τ : Y'.E → Bool) :
    (eqToHom hX.symm ≫ f ≫ eqToHom hY).val σ τ =
      f.val (σ ∘ cast (congrArg FoamCat.E hX)) (τ ∘ cast (congrArg FoamCat.E hY)) := by
  cases hX
  cases hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem transportedD_val (site : Site) (v w : OverlapVertex) :
    (transportedD (P := P) (k := k) site v w).val = edgeMatrix (P := P) site v w := by
  funext σ τ
  unfold transportedD
  rw [transport_val (overlap_obj site v) (overlap_obj site w)]
  exact congrFun (congrFun (differentialEntry_eq site v w) σ) τ

private theorem signedSlot_entry (v : OverlapVertex) (σ τ : OverlapArcs → Bool) :
    (signedSlot (P := P) (k := k) v).hom.val σ τ =
      (parity (overlapOdd v) : R) *
        Web.chi ((overlapWeb .left v).Adm σ ∧ τ ∘ overlapLabels = σ) := by
  rw [signedSlot_val]
  cases overlapOdd v <;> simp [parity, Web.relabelMat]

omit [Invertible (2 : R)] in
private theorem edgeScalar_compare (v w : OverlapVertex) (τ : OverlapArcs → Bool) :
    edgeScalar (P := P) .left v w (τ ∘ overlapLabels) * (parity (overlapOdd w) : R) =
      (parity (overlapOdd v) : R) *
        edgeScalar (P := P) .right (overlapVertex v) (overlapVertex w) τ := by
  have ha : (overlapWeb .right (overlapVertex v)).Adm τ ↔
      (overlapWeb .left v).Adm (τ ∘ overlapLabels) := by
    rw [← overlap_web, Web.relabel_adm]
  unfold edgeScalar
  rw [ha]
  rcases v with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩
  all_goals rcases w with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩
  all_goals simp [changeSign, changeArcs, overlapOdd, overlapVertex,
    overlapLabels, parity, Web.chi, Function.comp_apply]
  all_goals split_ifs <;> simp_all [eq_comm]

omit [Invertible (2 : R)] in
private theorem edgeScalar_zero_target (k : Type) [CommRing k] [Algebra k R]
    [Invertible (2 : R)] (site : Site) (v w : OverlapVertex)
    (σ : OverlapArcs → Bool) (h : ¬(overlapWeb site w).Adm σ) :
    edgeScalar (P := P) site v w σ = 0 := by
  by_contra hn
  apply h
  have hm : (transportedD (P := P) (k := k) site v w).val σ σ ≠ 0 := by
    simpa only [transportedD_val, edgeMatrix_diagonal, Matrix.diagonal_apply_eq] using hn
  exact ((transportedD (P := P) (k := k) site v w).property.supported σ σ hm).2.1

private theorem overlap_matrix_square (v w : OverlapVertex) :
    edgeMatrix (P := P) .left v w ⬝ (signedSlot (P := P) (k := k) w).hom.val =
      (signedSlot (P := P) (k := k) v).hom.val ⬝
        edgeMatrix (P := P) .right (overlapVertex v) (overlapVertex w) := by
  ext σ τ
  simp only [edgeMatrix_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, signedSlot_entry]
  by_cases hc : τ ∘ overlapLabels = σ
  · subst σ
    have h := edgeScalar_compare (P := P) v w τ
    by_cases hw : (overlapWeb .left w).Adm (τ ∘ overlapLabels)
    · by_cases hv : (overlapWeb .left v).Adm (τ ∘ overlapLabels)
      · simpa [Web.chi, hw, hv] using h
      · have hz : edgeScalar (P := P) .left v w (τ ∘ overlapLabels) = 0 := by
          simp [edgeScalar, Web.chi, hv]
        simp [Web.chi, hw, hv, hz]
    · have hz := edgeScalar_zero_target (P := P) (k := k) .left v w (τ ∘ overlapLabels) hw
      simp only [hz, zero_mul] at h
      by_cases hv : (overlapWeb .left v).Adm (τ ∘ overlapLabels)
      · simpa [Web.chi, hw, hv] using h
      · simp [Web.chi, hw, hv]
  · simp [Web.chi, hc]

/-- The signed physical recut commutes with every block of the two actual
three-crossing differentials. -/
theorem overlap_edge (v w : OverlapVertex) :
    (Site.left.expanded (P := P) (k := k)).complex.d v w ≫ (overlapBlock w).hom =
      (overlapBlock v).hom ≫
        (Site.right.expanded (P := P) (k := k)).complex.d (overlapVertex v) (overlapVertex w) := by
  have h : transportedD (P := P) (k := k) .left v w ≫ (signedSlot w).hom =
      (signedSlot v).hom ≫ transportedD .right (overlapVertex v) (overlapVertex w) := by
    apply FoamCat.hom_ext
    simpa only [FoamCat.comp_val, transportedD_val] using
      overlap_matrix_square (P := P) (k := k) v w
  apply (cancel_epi (eqToIso (overlap_obj (P := P) (k := k) .left v)).inv).mp
  apply (cancel_mono (eqToIso (overlap_obj (P := P) (k := k) .right (overlapVertex w))).hom).mp
  simpa [overlapBlock, transportedD, Category.assoc] using h

/-- The common actual MM9 middle complex, with its forward and inverse signed
presentation cylinders. -/
def overlapIso :
    (Site.left.expanded (P := P) (k := k)).complex ≅ Site.right.expanded.complex :=
  Cx.coordinateIso _ _ overlapVertex overlapBlock overlap_degree overlap_edge

private theorem transport_back_val {X Y X' Y' : FoamCat P k Bool} (hX : X = X') (hY : Y = Y')
    (f : X' ⟶ Y') (σ : X'.E → Bool) (τ : Y'.E → Bool) :
    (eqToHom hX ≫ f ≫ eqToHom hY.symm).val
      (σ ∘ cast (congrArg FoamCat.E hX)) (τ ∘ cast (congrArg FoamCat.E hY)) =
      f.val σ τ := by
  cases hX
  cases hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The actual middle block sends the physical color extension to the same
coloring with the transposition sign. -/
theorem overlapBlock_entry (v : OverlapVertex) (σ τ : OverlapArcs → Bool) :
    (overlapBlock (P := P) (k := k) v).hom.val
      (σ ∘ cast (congrArg FoamCat.E (overlap_obj .left v)))
      (τ ∘ cast (congrArg FoamCat.E (overlap_obj .right (overlapVertex v)))) =
      (parity (overlapOdd v) : R) *
        Web.chi ((overlapWeb .left v).Adm σ ∧ τ ∘ overlapLabels = σ) := by
  change (eqToHom (overlap_obj .left v) ≫ (signedSlot v).hom ≫
    eqToHom (overlap_obj .right (overlapVertex v)).symm).val _ _ = _
  rw [transport_back_val (overlap_obj .left v) (overlap_obj .right (overlapVertex v))]
  exact signedSlot_entry v σ τ

/-- The only middle vertex used by both parallel contractions in each degree. -/
def usedVertex (v : Bool) : OverlapVertex :=
  if v then ((false, true), true) else ((true, false), false)

/-- Extend the outgoing colors into the left middle resolution. The circle
color is free only in the degree-one path. -/
def leftMiddleColour (v : Bool) (σ : Bool → Bool) (z : Bool) : OverlapArcs → Bool :=
  if v then
    Sum.elim (Sum.elim (fun b => if b then σ false else z)
      (fun b => if b then σ false else z)) (fun b => σ (!b))
  else
    Sum.elim (Sum.elim (fun b => σ b) (fun b => σ (!b))) (fun b => σ (!b))

private theorem left_overlap_out (v : OverlapVertex) (b : Bool) :
    (overlapWeb .left v).out b = if b then .inr false else .inl (.inr true) := by
  cases b <;> rfl

/-- Both used resolutions carry the prescribed pigment states at the left cut. -/
theorem leftMiddleColour_adm (v : Bool) (σ : Bool → Bool) (z : Bool) :
    (overlapWeb .left (usedVertex v)).Adm (leftMiddleColour v σ z) := by
  cases v <;> simp [Web.Adm, left_overlap_out, overlap_next, overlapOpenWeb, Web.tensor,
    joinArcs, Site.joinedSpectator, Equiv.swap_apply_def, Web.bigonResolution_next,
    Web.smoothing, usedVertex, leftMiddleColour, Sum.forall, Bool.forall_bool]

end ExoticS4.Gl2.Tangle.MovieMove.MM9
