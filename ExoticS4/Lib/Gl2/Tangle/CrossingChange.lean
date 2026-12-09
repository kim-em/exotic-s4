/- Local maps in two exteriors with the same resolutions (MWW Definition 3.7). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ContextGrading

/-!
# Exteriors with the same resolutions

The front and back diagrams of the sweep have the same resolutions, but opposite signs at the
external crossings. A match of two diagrams is a bijection of their resolutions with an
identification of the webs. The quantum shifts and the homological degrees may differ. If the
entries of two local maps differ by a factor at matched resolutions, then so do the entries of the
maps placed in matched exteriors.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} {C D E : Type}

/-- An identification of the webs of two objects, without their shifts. -/
structure FoamCat.WebMatch (X Y : FoamCat P k C) where
  /-- The bijection of arcs. -/
  arc : X.E ≃ Y.E
  next : ∀ x, arc (X.web.next x) = Y.web.next (arc x)
  out : ∀ c, arc (X.web.out c) = Y.web.out c

namespace FoamCat.WebMatch
variable {X Y : FoamCat P k C} {X' Y' : FoamCat P k D}

/-- A web is matched with itself. -/
def refl (X : FoamCat P k C) : X.WebMatch X := ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- The outgoing ends correspond. -/
theorem mem_range (m : X.WebMatch Y) (x : X.E) :
    m.arc x ∈ Set.range Y.web.out ↔ x ∈ Set.range X.web.out := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, m.arc.injective ((m.out c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (m.out c).symm⟩

/-- Admissible colourings correspond. -/
theorem adm (m : X.WebMatch Y) (σ : Y.E → Bool) : X.web.Adm (σ ∘ m.arc) ↔ Y.web.Adm σ := by
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := m.arc.surjective y
    rw [← m.next]
    exact h x fun hx => hy ((m.mem_range x).mpr hx)
  · intro h x hx
    exact (congrArg σ (m.next x)).trans (h _ fun hy => hx ((m.mem_range x).mp hy))

/-- The projections onto the admissible colourings correspond. -/
theorem proj (m : X.WebMatch Y) (σ τ : Y.E → Bool) :
    (X.web.proj : Matrix _ _ R) (σ ∘ m.arc) (τ ∘ m.arc) = Y.web.proj σ τ := by
  classical
  simp only [Web.proj, Matrix.diagonal_apply, m.arc.surjective.injective_comp_right.eq_iff,
    m.adm]

/-- The colours of the outgoing ends correspond. -/
theorem bdOut (m : X.WebMatch Y) (σ : X.E → Bool) :
    Y.web.bdOut (σ ∘ m.arc.symm) = X.web.bdOut σ :=
  funext fun c => congrArg σ ((m.arc.symm_apply_eq).mpr (m.out c).symm)

/-- The colours of the incoming ends correspond. -/
theorem bdIn (m : X.WebMatch Y) (σ : X.E → Bool) : Y.web.bdIn (σ ∘ m.arc.symm) = X.web.bdIn σ :=
  funext fun c => congrArg σ ((m.arc.symm_apply_eq).mpr
    (((m.next _).trans (congrArg Y.web.next (m.out c))).symm))

/-- Disjoint unions of matched webs are matched. -/
def tensor (m : X.WebMatch Y) (m' : X'.WebMatch Y') :
    (FoamCat.tensorObj X X').WebMatch (FoamCat.tensorObj Y Y') where
  arc := sumCongr m.arc m'.arc
  next := by rintro (x | x); exacts [congrArg Sum.inl (m.next x), congrArg Sum.inr (m'.next x)]
  out := by rintro (x | x); exacts [congrArg Sum.inl (m.out x), congrArg Sum.inr (m'.out x)]

end FoamCat.WebMatch

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Permuting the incoming ends of matched webs. -/
def FoamCat.WebMatch.reglue {X Y : FoamCat P k C} (m : X.WebMatch Y) (θ : Perm C) :
    ((FoamCat.reglue θ).obj X).WebMatch ((FoamCat.reglue θ).obj Y) where
  arc := m.arc
  next := fun x => by
    by_cases hx : x ∈ Set.range X.web.out
    · obtain ⟨c, rfl⟩ := hx
      exact (congrArg m.arc (X.web.reglue_next_out θ c)).trans ((m.next _).trans
        ((congrArg Y.web.next (m.out _)).trans ((Y.web.reglue_next_out θ c).symm.trans
          (congrArg (Y.web.reglue θ).next (m.out c).symm))))
    · exact (congrArg m.arc (X.web.reglue_next_of_notMem θ hx)).trans ((m.next x).trans
        (Y.web.reglue_next_of_notMem θ fun hy => hx ((m.mem_range x).mp hy)).symm)
  out := m.out

/-- Gluing ends of matched webs. -/
def FoamCat.WebMatch.reindex {X Y : FoamCat P k C} (m : X.WebMatch Y) (f : D ↪ C) :
    ((FoamCat.reindex f).obj X).WebMatch ((FoamCat.reindex f).obj Y) :=
  ⟨m.arc, m.next, fun c => m.out (f c)⟩

/-- A bijection of the resolutions of two diagrams with an identification of the webs. -/
structure Diagram.Match (X Y : Diagram P k C) where
  /-- The bijection of resolutions. -/
  index : X.complex.X.ι ≃ Y.complex.X.ι
  /-- The webs of corresponding resolutions. -/
  web : ∀ i, (X.complex.X.X i).WebMatch (Y.complex.X.X (index i))

namespace Diagram.Match

/-- A diagram is matched with itself. -/
def refl (X : Diagram P k C) : X.Match X := ⟨Equiv.refl _, fun _ => .refl _⟩

/-- The identity has the same entries at matched resolutions. -/
theorem id_entry {X Y : Diagram P k C} (m : X.Match Y) (i j : X.complex.X.ι)
    (σ : (Y.complex.X.X (m.index i)).E → Bool) (τ : (Y.complex.X.X (m.index j)).E → Bool) :
    ((𝟙 X.complex.X : X.complex.X ⟶ X.complex.X) i j).val (σ ∘ (m.web i).arc) (τ ∘ (m.web j).arc) =
      ((𝟙 Y.complex.X : Y.complex.X ⟶ Y.complex.X) (m.index i) (m.index j)).val σ τ := by
  by_cases h : i = j
  · subst h
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    exact (m.web i).proj σ τ
  · rw [Mat_.id_apply_of_ne _ _ _ h, Mat_.id_apply_of_ne _ _ _ (m.index.injective.ne h)]
    rfl

/-- Changing a positive crossing to a negative one exchanges its two resolutions. -/
def crossingChange (X : FoamCat P k C) (a b : X.E) (h : a ≠ b) :
    (Diagram.positive X a b h).Match (.negative (X.surgery a b) a b h) where
  index := Equiv.boolNot
  web
    | false => ⟨Equiv.refl _, fun x => (swap_apply_self a b (X.web.next x)).symm, fun _ => rfl⟩
    | true => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- Disjoint unions of matched diagrams are matched. -/
def tensor {X Y : Diagram P k C} {X' Y' : Diagram P k D} (m : X.Match Y) (m' : X'.Match Y') :
    (Diagram.tensor X X').Match (.tensor Y Y') :=
  ⟨prodCongr m.index m'.index, fun i => (m.web i.1).tensor (m'.web i.2)⟩

/-- Permuting the incoming ends of matched diagrams. -/
def reglue {X Y : Diagram P k C} (m : X.Match Y) (θ : Perm C) :
    (Diagram.reglue θ X).Match (.reglue θ Y) := ⟨m.index, fun i => (m.web i).reglue θ⟩

/-- Gluing ends of matched diagrams. -/
def close {X Y : Diagram P k C} (m : X.Match Y) (f : D ↪ C) :
    (Diagram.close f X).Match (.close f Y) := ⟨m.index, fun i => (m.web i).reindex f⟩

end Diagram.Match

namespace DiagramContext

/-- Two exteriors of the same shape with matched diagrams outside the hole. -/
inductive Match : {D : Type} → DiagramContext P k C D → DiagramContext P k C D → Type _
  | hole : Match .hole .hole
  | left {D E : Type} {H H' : DiagramContext P k C D} {X X' : Diagram P k E} :
      Match H H' → X.Match X' → Match (.left H X) (.left H' X')
  | right {D E : Type} {X X' : Diagram P k D} {H H' : DiagramContext P k C E} :
      X.Match X' → Match H H' → Match (.right X H) (.right X' H')
  | reglue {D : Type} (θ : Perm D) {H H' : DiagramContext P k C D} :
      Match H H' → Match (.reglue θ H) (.reglue θ H')
  | close {D E : Type} (f : E ↪ D) {H H' : DiagramContext P k C D} :
      Match H H' → Match (.close f H) (.close f H')

namespace Match

/-- Insert matched diagrams in matched exteriors. -/
def plug {X Y : Diagram P k C} (m : X.Match Y) : {D : Type} → {H H' : DiagramContext P k C D} →
    H.Match H' → (H.plug X).Match (H'.plug Y)
  | _, _, _, .hole => m
  | _, _, _, .left h e => (h.plug m).tensor e
  | _, _, _, .right e h => e.tensor (h.plug m)
  | _, _, _, .reglue θ h => (h.plug m).reglue θ
  | _, _, _, .close f h => (h.plug m).close f

/-- The local resolutions at matched resolutions are matched. -/
theorem localState_plug {X Y : Diagram P k C} (m : X.Match Y) : {D : Type} →
    {H H' : DiagramContext P k C D} → (h : H.Match H') → (i : (H.plug X).complex.X.ι) →
    H'.localState Y ((h.plug m).index i) = m.index (H.localState X i)
  | _, _, _, .hole, _ => rfl
  | _, _, _, .left h _, i => h.localState_plug m i.1
  | _, _, _, .right _ h, i => h.localState_plug m i.2
  | _, _, _, .reglue _ h, i => h.localState_plug m i
  | _, _, _, .close _ h, i => h.localState_plug m i

/-- If the entries of two local maps differ by a factor at the local resolutions, then so do the
entries of the two placed maps (MWW Proposition 3.13, lines 686–694). -/
theorem map_entry {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (φ : X.complex ⟶ Y.complex) (φ' : X'.complex ⟶ Y'.complex) (c : R) :
    {D : Type} → {H H' : DiagramContext P k C D} → (h : H.Match H') →
    (i : (H.plug X).complex.X.ι) → (j : (H.plug Y).complex.X.ι) →
    (∀ σ τ, (φ.f (H.localState X i) (H.localState Y j)).val
        (σ ∘ (m.web _).arc) (τ ∘ (l.web _).arc) =
      c * (φ'.f (m.index (H.localState X i)) (l.index (H.localState Y j))).val σ τ) →
    ∀ σ τ, ((H.map φ).f i j).val (σ ∘ ((h.plug m).web i).arc) (τ ∘ ((h.plug l).web j).arc) =
      c * ((H'.map φ').f ((h.plug m).index i) ((h.plug l).index j)).val σ τ
  | _, _, _, .hole, _, _, hc => hc
  | _, _, _, .left h e, i, j, hc => fun σ τ =>
    (congrArg₂ (· * ·) (h.map_entry m l φ φ' c i.1 j.1 hc (σ ∘ Sum.inl) (τ ∘ Sum.inl))
      (e.id_entry i.2 j.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr))).trans (mul_assoc _ _ _)
  | _, _, _, .right e h, i, j, hc => fun σ τ =>
    (congrArg₂ (· * ·) (e.id_entry i.1 j.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl))
      (h.map_entry m l φ φ' c i.2 j.2 hc (σ ∘ Sum.inr) (τ ∘ Sum.inr))).trans
        (mul_left_comm _ _ _)
  | _, _, _, .reglue _ h, i, j, hc => h.map_entry m l φ φ' c i j hc
  | _, _, _, .close f h, i, j, hc => fun σ τ => by
    refine (Matrix.diagonal_mul _ _ _ _).trans (Eq.trans ?_
      (congrArg _ (Matrix.diagonal_mul _ _ _ _).symm))
    refine (congrArg₂ (· * ·) (congrArg Web.chi (propext (((h.plug m).web i).reindex f |>.adm σ)))
      (h.map_entry m l φ φ' c i j hc σ τ)).trans (mul_left_comm _ _ _)

end Match
end DiagramContext

end ExoticS4.Gl2.Tangle
