/- The RII moves of the sweep as maps which agree in equal external degree. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ClosedSweep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedR2

/-!
# The RII moves and the external degree

Two cancelling external crossings have opposite external degrees, and exactly one of them is counted
in the sign of the sweep. The RII maps vanish unless both are turnbacks or neither is (MWW
Lemma 3.10), and then the external degree is zero. The sign of two turnbacks is the sign between the
front and back maps (MWW Lemma 3.11).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical Diagram
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type}

/-- Front and back maps agree if their entries differ by the signs of the weights and the nonzero
entries keep the external degrees. -/
theorem SweepAgreement.ofSign {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {g : X.complex.X.ι → SweepWeight}
    {g' : Y.complex.X.ι → SweepWeight}
    (h : ∀ i j σ τ, (ψ.f (m.index i) (l.index j)).val σ τ = (((g i).sign * (g' j).sign : ℤ) : R) *
      (φ.f i j).val (σ ∘ (m.web i).arc) (τ ∘ (l.web j).arc))
    (hp : Preserves (fun i => ((g i).1, (g i).2.1)) (fun j => ((g' j).1, (g' j).2.1)) φ.f) :
    SweepAgreement m l φ ψ g g' := by
  have key : m.pullback l ψ.f = fun i j => ((g i).sign * (g' j).sign) •
      (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j := by
    funext i j
    refine Subtype.ext (funext fun σ => funext fun τ => ?_)
    have e₁ : (σ ∘ (m.web i).arc.symm) ∘ (m.web i).arc = σ :=
      funext fun x => congrArg σ ((m.web i).arc.symm_apply_apply x)
    have e₂ : (τ ∘ (l.web j).arc.symm) ∘ (l.web j).arc = τ :=
      funext fun x => congrArg τ ((l.web j).arc.symm_apply_apply x)
    refine (h i j _ _).trans ?_
    rw [e₁, e₂]
    exact (zsmul_eq_mul ((φ.f i j).val σ τ) ((g i).sign * (g' j).sign)).symm
  have hf := hp.forget
  refine ⟨fun i j hn => (congrArg (fun p : ℤ × ℤ => p.1) (hf i j hn)).le, ?_, ?_⟩
  · rw [key]
    exact fun i j hn => (congrArg (fun p : ℤ × ℤ => p.2) (hf i j fun hz => hn (by
      simp only [hz, smul_zero]))).le
  · rw [key]
    funext i j
    by_cases hz : (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j = 0
    · simp only [gradePart, hz, ite_self, smul_zero]
    · have e₁ : (g i).1 = (g' j).1 := congrArg (fun p : ℤ × ℤ => p.1) (hf i j hz)
      have e₂ : (g i).2.1 = (g' j).2.1 := congrArg (fun p : ℤ × ℤ => p.2) (hf i j hz)
      have e₃ : (g i).sign * (g' j).sign * ((g i).sign * (g' j).sign) = 1 := by
        rw [mul_mul_mul_comm, SweepWeight.sign_sq, SweepWeight.sign_sq, one_mul]
      simp only [gradePart, e₁, e₂, ite_true, smul_smul, e₃, one_smul]

/-- Replace the weights by equal ones. -/
theorem SweepAgreement.congr_weight {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {g a : X.complex.X.ι → SweepWeight}
    {g' b : Y.complex.X.ι → SweepWeight} (h : SweepAgreement m l φ ψ g g') (e : ∀ i, g i = a i)
    (e' : ∀ j, g' j = b j) : SweepAgreement m l φ ψ a b := by
  rw [← funext e, ← funext e']
  exact h

namespace TransposeSign
variable {X Y : Diagram P k C} {e : Cx.HEquiv X.complex Y.complex}
  {g : X.complex.X.ι → SweepWeight} {g' : Y.complex.X.ι → SweepWeight}

/-- An equivalence whose inverse is its signed transpose agrees with its mirror image, if its
nonzero entries keep the external degrees. -/
theorem agreement (h : TransposeSign e.hom.f e.inv.f (fun i => ((g i).sign : R)))
    (hp : Preserves (fun i => ((g i).1, (g i).2.1)) (fun j => ((g' j).1, (g' j).2.1)) e.hom.f)
    (hs : ∀ j, (g' j).sign = 1) :
    SweepAgreement X.mirrorMatch Y.mirrorMatch e.hom (mirrorEquiv e).hom g g' :=
  .ofSign (fun i j σ τ => by rw [hs, mul_one]; exact h.mirror i j σ τ) hp

/-- The same holds for the inverse equivalence. -/
theorem agreement_inv (h : TransposeSign e.hom.f e.inv.f (fun i => ((g i).sign : R)))
    (hp : Preserves (fun i => ((g i).1, (g i).2.1)) (fun j => ((g' j).1, (g' j).2.1)) e.hom.f)
    (hs : ∀ j, (g' j).sign = 1) :
    SweepAgreement Y.mirrorMatch X.mirrorMatch e.inv (mirrorEquiv e).inv g' g := by
  refine .ofSign (fun j i τ σ => ?_) fun j i hn => (hp i j fun hz => hn ?_).symm
  · have he : (mirrorEquiv e.symm).hom = (mirrorEquiv e).inv := (Category.assoc _ _ _).symm
    have h₁ := mirrorEquiv_match e.symm j i τ σ
    rw [he] at h₁
    refine h₁.trans ?_
    have h₂ : (((g i).sign : ℤ) : R) * ((g i).sign : ℤ) = 1 := by
      rw [← Int.cast_mul, SweepWeight.sign_sq, Int.cast_one]
    rw [hs, one_mul, h i j, ← mul_assoc, h₂, one_mul]
    rfl
  · refine FoamCat.hom_ext (funext fun τ => funext fun σ => ?_)
    rw [h i j σ τ, hz]
    exact mul_zero _

end TransposeSign

/-- Only the signs of the nonzero entries matter. -/
theorem TransposeSign.congr_support {M N : Mat_ (FoamCat P k C)} {f : M ⟶ N} {g : N ⟶ M}
    {s t : M.ι → R} (h : TransposeSign f g s) (e : ∀ i j, f i j ≠ 0 → s i = t i) :
    TransposeSign f g t := by
  intro i j σ τ
  rw [h i j σ τ]
  by_cases hz : f i j = 0
  · have h₀ : (f i j).val σ τ = 0 := congrArg (fun a => a.val σ τ) hz
    rw [h₀, mul_zero, mul_zero]
  · rw [e i j hz]

/-- The weight of the resolutions of a positive crossing and the negative crossing which cancels it.
Exactly one of them is counted in the sign. -/
def cancellingWeight (c : Bool) (p : Bool × Bool) : SweepWeight :=
  (CrossingKind.external c).weight (!p.1) +
    if p.2 then (-1, 1, .ofMul (if c then 1 else -1)) else 0

/-- If both crossings are turnbacks or neither is, the external degrees are zero and the sign is
that of the RII maps (MWW Lemmas 3.10 and 3.11, lines 579–601). -/
theorem cancellingWeight_palindromic (c : Bool) {p : Bool × Bool} (h : p.1 ≠ p.2) :
    (cancellingWeight c p).1 = 0 ∧ (cancellingWeight c p).2.1 = 0 ∧
      (cancellingWeight c p).sign = if p = (false, true) then -1 else 1 := by
  revert h
  revert p c
  decide

section Site
variable [Fintype C] [DecidableEq C] {s : C → Bool} (a : Site s) (c : Bool)

/-- The weight of the resolutions of two cancelling crossings at a site. -/
def Site.weight (i : (stack s (a.crossing (P := P) (k := k) true) (a.crossing false)).complex.X.ι) :
    SweepWeight := cancellingWeight c (a.state i.1 i.2)

private theorem Site.weight_sign :
    TransposeSign (a.cancel (P := P) (k := k)).hom.f a.cancel.inv.f
      (fun i => ((a.weight c i).sign : R)) :=
  a.cancel_sign.congr_support fun i j hn => by
    have h := (cancellingWeight_palindromic c (of_eq_true (a.cancel_support i j hn))).2.2
    have e (p : Bool × Bool) : (FoamCat.RII.Parallel.turnbackSign p : R) =
        ((if p = (false, true) then -1 else 1 : ℤ) : R) := by
      unfold FoamCat.RII.Parallel.turnbackSign
      split_ifs <;> simp
    exact (e _).trans (congrArg (Int.cast : ℤ → R) h).symm

private theorem Site.weight_preserves :
    Preserves (fun i => ((a.weight (P := P) (k := k) c i).1, (a.weight (P := P) (k := k) c i).2.1))
      (fun _ => ((0 : SweepWeight).1, (0 : SweepWeight).2.1)) (a.cancel (P := P) (k := k)).hom.f :=
  fun i j hn => by
    have h := cancellingWeight_palindromic c (of_eq_true (a.cancel_support i j hn))
    exact Prod.ext h.1 h.2.1

/-- The RII removal of two external crossings and its mirror image agree in equal external
degree. -/
theorem Site.removal_agreement :
    SweepAgreement (stack s (a.crossing (P := P) (k := k) true) (a.crossing false)).mirrorMatch
      strandsDiagram.mirrorMatch a.cancel.hom (mirrorEquiv a.cancel).hom (a.weight c)
      (fun _ => 0) :=
  (a.weight_sign c).agreement (a.weight_preserves c) fun _ => rfl

/-- The RII insertion of two external crossings and its mirror image agree in equal external
degree. -/
theorem Site.insertion_agreement :
    SweepAgreement strandsDiagram.mirrorMatch
      (stack s (a.crossing (P := P) (k := k) true) (a.crossing false)).mirrorMatch
      a.cancel.inv (mirrorEquiv a.cancel).inv (fun _ => 0) (a.weight c) :=
  (a.weight_sign c).agreement_inv (a.weight_preserves c) fun _ => rfl

end Site

end ExoticS4.Gl2.Tangle.SweepAround
