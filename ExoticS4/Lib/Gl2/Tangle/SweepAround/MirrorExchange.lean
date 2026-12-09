/- The exchange of the front and back diagrams of the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Agreement

/-!
# The exchange of front and back

The front diagram of two cancelling external crossings is the mirror image of the back diagram. The
matches of the resolutions used in the sweep are inverse to those with the mirror image. An
equivalence of back diagrams whose inverse is its signed transpose therefore agrees with the mirror
equivalence of the front diagrams.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical Diagram
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- A resolution with a colouring of its arcs. -/
abbrev ColouredState (X : Diagram P k C) : Type :=
  (i : X.complex.X.ι) × ((X.complex.X.X i).E → Bool)

/-- The first diagram is the mirror image of the second, and the match is inverse to that with the
mirror image. -/
inductive IsMirror {X : Diagram P k C} : {X' : Diagram P k C} → X'.Match X → Prop
  | intro (m : X.mirror.Match X) (h : ∀ (i : X.complex.X.ι)
      (σ : (X.mirror.complex.X.X (X.mirrorMatch.index i)).E → Bool),
      (⟨m.index (X.mirrorMatch.index i), σ ∘ (m.web _).arc.symm⟩ : ColouredState X) =
        ⟨i, σ ∘ (X.mirrorMatch.web i).arc⟩) : IsMirror m

namespace IsMirror

/-- Vertical composition. -/
theorem stack (s : C → Bool) {X X' Y Y' : Diagram P k C} {m : X'.Match X} {l : Y'.Match Y}
    (hm : IsMirror m) (hl : IsMirror l) : IsMirror (stackMatch s m l) := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨l, hl⟩ := hl
  refine .intro (X := Vertical.stack s X Y) _ fun i σ => ?_
  have h₁ := hm i.1 (σ ∘ Sum.inl)
  have h₂ := hl i.2 (σ ∘ Sum.inr)
  let F (p : ColouredState X) (q : ColouredState Y) : ColouredState (Vertical.stack s X Y) :=
    ⟨(p.1, q.1), Sum.elim p.2 q.2⟩
  refine Eq.trans ?_ ((congrArg₂ F h₁ h₂).trans ?_)
  · exact congrArg (Sigma.mk _) (funext fun x => by rcases x with x | x <;> rfl)
  · exact congrArg (Sigma.mk _) (funext fun x => by rcases x with x | x <;> rfl)

section Crossing
variable [Fintype C] [DecidableEq C]

/-- Parallel strands. -/
theorem strands : IsMirror (.refl (strandsDiagram (P := P) (k := k) (C := C))) :=
  IsMirror.intro (P := P) (k := k) (X := strandsDiagram (C := C)) (.refl strandsDiagram)
    fun _ _ => rfl

variable {a b : C} (h : a ≠ b)

private theorem positive {ρ ρ' : Perm C} (u : swap a b * ρ = ρ')
    (w : ∀ i, ((Diagram.negative (permWeb (P := P) (k := k) ρ') a b h).complex.X.X i).WebMatch
      ((Diagram.positive (permWeb (P := P) (k := k) ρ) a b h).complex.X.X (!i)))
    (h₀ : ∀ x : C, (w false).arc x = x) (h₁ : ∀ x : C, (w true).arc x = x) :
    IsMirror (X := .positive (permWeb (P := P) (k := k) ρ) a b h)
      (X' := .negative (permWeb ρ') a b h) ⟨Equiv.boolNot, w⟩ := by
  subst u
  refine .intro (X := .positive (permWeb (P := P) (k := k) ρ) a b h) _ fun i σ => ?_
  have k₀ : (w false).arc = Equiv.refl C := Equiv.ext h₀
  have k₁ : (w true).arc = Equiv.refl C := Equiv.ext h₁
  cases i
  · exact congrArg (Sigma.mk _) (congrArg (fun e : C ≃ C => σ ∘ e.symm) k₁)
  · exact congrArg (Sigma.mk _) (congrArg (fun e : C ≃ C => σ ∘ e.symm) k₀)

private theorem negative {ρ ρ' : Perm C} (u : swap a b * ρ = ρ')
    (w : ∀ i, ((Diagram.positive (permWeb (P := P) (k := k) ρ') a b h).complex.X.X i).WebMatch
      ((Diagram.negative (permWeb (P := P) (k := k) ρ) a b h).complex.X.X (!i)))
    (h₀ : ∀ x : C, (w false).arc x = x) (h₁ : ∀ x : C, (w true).arc x = x) :
    IsMirror (X := .negative (permWeb (P := P) (k := k) ρ) a b h)
      (X' := .positive (permWeb ρ') a b h) ⟨Equiv.boolNot, w⟩ := by
  subst u
  refine .intro (X := .negative (permWeb (P := P) (k := k) ρ) a b h) _ fun i σ => ?_
  have k₀ : (w false).arc = Equiv.refl C := Equiv.ext h₀
  have k₁ : (w true).arc = Equiv.refl C := Equiv.ext h₁
  cases i
  · exact congrArg (Sigma.mk _) (congrArg (fun e : C ≃ C => σ ∘ e.symm) k₁)
  · exact congrArg (Sigma.mk _) (congrArg (fun e : C ≃ C => σ ∘ e.symm) k₀)

/-- An external crossing which is positive in the front diagram. -/
theorem change : IsMirror (strandChange (P := P) (k := k) h) :=
  negative h (mul_one _) _ (fun _ => rfl) (fun _ => rfl)

/-- An external crossing which is negative in the front diagram. -/
theorem changeBack : IsMirror (strandChangeBack (P := P) (k := k) h) :=
  positive h (swap_mul_self a b) _ (fun _ => rfl) (fun _ => rfl)

end Crossing

private theorem mirror_entry {X Y : Diagram P k C} {m : X.mirror.Match X} {l : Y.mirror.Match Y}
    (hm : ∀ (i : X.complex.X.ι) (σ : (X.mirror.complex.X.X (X.mirrorMatch.index i)).E → Bool),
      (⟨m.index (X.mirrorMatch.index i), σ ∘ (m.web _).arc.symm⟩ : ColouredState X) =
        ⟨i, σ ∘ (X.mirrorMatch.web i).arc⟩)
    (hl : ∀ (i : Y.complex.X.ι) (σ : (Y.mirror.complex.X.X (Y.mirrorMatch.index i)).E → Bool),
      (⟨l.index (Y.mirrorMatch.index i), σ ∘ (l.web _).arc.symm⟩ : ColouredState Y) =
        ⟨i, σ ∘ (Y.mirrorMatch.web i).arc⟩)
    (φ : Y.complex ⟶ X.complex) (i j σ τ) :
    ((mirrorMap φ).f i j).val σ τ = (φ.f (l.index j) (m.index i)).val (τ ∘ (l.web j).arc.symm)
      (σ ∘ (m.web i).arc.symm) := by
  obtain ⟨i, rfl⟩ := X.mirrorMatch.index.surjective i
  obtain ⟨j, rfl⟩ := Y.mirrorMatch.index.surjective j
  let F (p : ColouredState X) (q : ColouredState Y) : R := (φ.f q.1 p.1).val q.2 p.2
  exact (mirrorMap_match φ i j σ τ).trans (congrArg₂ F (hm i σ) (hl j τ)).symm

theorem eq {X X' : Diagram P k C} {m : X'.Match X} (hm : IsMirror m) : X.mirror = X' := by
  cases hm
  rfl

section Exchange
variable {X X' Y Y' : Diagram P k C} {m : X'.Match X} {l : Y'.Match Y} (hm : IsMirror m)
  (hl : IsMirror l) (e : Cx.HEquiv X.complex Y.complex)

/-- The equivalence of the front diagrams which is the mirror image of one of the back diagrams. -/
def equiv : Cx.HEquiv X'.complex Y'.complex :=
  cast (congrArg₂ (fun X Y : Diagram P k C => Cx.HEquiv X.complex Y.complex) hm.eq hl.eq)
    (mirrorEquiv e)

/-- The mirror equivalence of the front diagrams agrees with that of the back diagrams in equal
external degree, if the inverse of the back equivalence is its signed transpose and its nonzero
entries have external degree zero. The same holds for the inverse equivalences. -/
theorem exchange {g : X'.complex.X.ι → SweepWeight} {t : X.complex.X.ι → R}
    (h : TransposeSign e.hom.f e.inv.f t)
    (hs : ∀ i j, e.hom.f (m.index i) j ≠ 0 →
      (g i).1 = 0 ∧ (g i).2.1 = 0 ∧ t (m.index i) = ((g i).sign : R)) :
    SweepAgreement m l (hm.equiv hl e).hom e.hom g (fun _ => 0) ∧
      SweepAgreement l m (hm.equiv hl e).inv e.inv (fun _ => 0) g := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨l, hl⟩ := hl
  have h₁ (i j σ τ) : ((mirrorEquiv e).hom.f i j).val σ τ = t (m.index i) *
      (e.hom.f (m.index i) (l.index j)).val (σ ∘ (m.web i).arc.symm) (τ ∘ (l.web j).arc.symm) :=
    (mirror_entry hm hl e.inv i j σ τ).trans (h _ _ _ _)
  have h₂ (i j σ τ) : ((mirrorEquiv e).inv.f j i).val τ σ =
      (e.hom.f (m.index i) (l.index j)).val (σ ∘ (m.web i).arc.symm) (τ ∘ (l.web j).arc.symm) := by
    have he : (mirrorEquiv e.symm).hom = (mirrorEquiv e).inv := (Category.assoc _ _ _).symm
    rw [← he]
    exact mirror_entry hl hm e.hom j i τ σ
  have hz {i j} (z : e.hom.f (m.index i) (l.index j) = 0) (σ τ) :
      (e.hom.f (m.index i) (l.index j)).val σ τ = 0 := congrArg (fun a => a.val σ τ) z
  have hc {X Y : Diagram P k C} (m : X.Match Y) (i) (σ : (Y.complex.X.X (m.index i)).E → Bool) :
      (σ ∘ (m.web i).arc) ∘ (m.web i).arc.symm = σ :=
    funext fun x => congrArg σ ((m.web i).arc.apply_symm_apply x)
  have hq (w : SweepWeight) : ((w.sign : ℤ) : R) * (w.sign : ℤ) = 1 := by
    rw [← Int.cast_mul, SweepWeight.sign_sq, Int.cast_one]
  have h0 : (0 : SweepWeight).sign = 1 := rfl
  change SweepAgreement m l (mirrorEquiv e).hom e.hom g (fun _ => 0) ∧
    SweepAgreement l m (mirrorEquiv e).inv e.inv (fun _ => 0) g
  refine ⟨.ofSign (fun i j σ τ => ?_) fun i j hn => ?_,
    .ofSign (fun j i τ σ => ?_) fun j i hn => ?_⟩
  · rw [h₁, hc, hc, h0, mul_one]
    by_cases z : e.hom.f (m.index i) (l.index j) = 0
    · rw [hz z, mul_zero, mul_zero]
    · rw [(hs i _ z).2.2, ← mul_assoc, hq, one_mul]
  · have w := hs i (l.index j) fun z => hn (FoamCat.hom_ext (funext fun σ => funext fun τ => by
      rw [h₁, hz z, mul_zero]; rfl))
    exact Prod.ext w.1 w.2.1
  · rw [h₂, hc, hc, h0, one_mul, h]
    by_cases z : e.hom.f (m.index i) (l.index j) = 0
    · rw [hz z, mul_zero, mul_zero]
    · rw [(hs i _ z).2.2]
  · have w := hs i (l.index j) fun z => hn (FoamCat.hom_ext (funext fun τ => funext fun σ => by
      rw [h₂, hz z]; rfl))
    exact Prod.ext w.1.symm w.2.1.symm

end Exchange
end IsMirror
end ExoticS4.Gl2.Tangle.SweepAround
