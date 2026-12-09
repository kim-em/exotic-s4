/- Composition of front and back maps which agree up to signs in equal external degree. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SignedAgreement

/-!
# Weights of the resolutions

Each resolution in the sweep has an external degree in the front diagram, one in the back diagram,
and the sign of its turnbacks at every second external crossing. Together they form its weight. The
front and back maps agree if both are filtered and their parts in equal external degree agree up to
the signs of the two ends. This is closed under composition (MWW Corollary 3.14, lines 695–701),
holds for changes of cuts which keep the weights, and is kept by matched exteriors.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {B C : Type}

/-- The external degrees in the front and back diagrams, and a sign. -/
abbrev SweepWeight := ℤ × ℤ × Additive ℤˣ

namespace SweepWeight

/-- The sign of a weight. -/
def sign (w : SweepWeight) : ℤ := (w.2.2.toMul : ℤˣ)

theorem sign_add (w w' : SweepWeight) : (w + w').sign = w.sign * w'.sign := rfl

theorem sign_sq (w : SweepWeight) : w.sign * w.sign = 1 := by
  rcases Int.units_eq_one_or w.2.2.toMul with h | h <;> simp [sign, h]

end SweepWeight

/-- Filtered front and back maps which agree in equal external degree, up to the signs of the two
ends. -/
abbrev SweepAgreement {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (φ : X.complex ⟶ Y.complex) (ψ : X'.complex ⟶ Y'.complex) (g : X.complex.X.ι → SweepWeight)
    (g' : Y.complex.X.ι → SweepWeight) : Prop :=
  SignedAgreement m l φ ψ (fun i => (g i).1) (fun i => (g i).2.1) (fun i => (g' i).1)
    (fun i => (g' i).2.1) (fun i j => (g i).sign * (g' j).sign)

private theorem signs_comp {A : Type*} [Category A] [Preadditive A] {M N K : Mat_ A}
    {a : M.ι → ℤ} {b : N.ι → ℤ} {c : K.ι → ℤ} (hb : ∀ j, b j * b j = 1) (f : M ⟶ N) (g : N ⟶ K) :
    (show M ⟶ N from fun i j => (a i * b j) • f i j) ≫
      (show N ⟶ K from fun j l => (b j * c l) • g j l) =
        fun i l => (a i * c l) • (f ≫ g) i l := by
  funext i l
  rw [Mat_.comp_apply, Mat_.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
  congr 1
  linear_combination (a i * c l) * hb j

namespace SweepAgreement

/-- **MWW Corollary 3.14** (lines 695–701): the agreement is closed under composition. -/
theorem comp {X X' Y Y' Z Z' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'} {q : Z.Match Z'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {φ' : Y.complex ⟶ Z.complex}
    {ψ' : Y'.complex ⟶ Z'.complex} {g : X.complex.X.ι → SweepWeight}
    {g' : Y.complex.X.ι → SweepWeight} {g'' : Z.complex.X.ι → SweepWeight}
    (h : SweepAgreement m l φ ψ g g') (h' : SweepAgreement l q φ' ψ' g' g'') :
    SweepAgreement m q (φ ≫ φ') (ψ ≫ ψ') g g'' := by
  have front : FoamCat.forgetDegree.mapMat_.map (φ ≫ φ').f =
      (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) ≫
        FoamCat.forgetDegree.mapMat_.map φ'.f := FoamCat.forgetDegree.mapMat_.map_comp φ.f φ'.f
  have back : m.pullback q (ψ ≫ ψ').f = m.pullback l ψ.f ≫ l.pullback q ψ'.f :=
    (m.pullback_comp l q ψ.f ψ'.f).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [front]
    exact h.front_filtered.comp h'.front_filtered
  · rw [back]
    exact h.back_filtered.comp h'.back_filtered
  · rw [front, back, gradePart_comp h.front_filtered h'.front_filtered,
      gradePart_comp h.back_filtered h'.back_filtered]
    refine (congrArg₂ (fun (a : webs X ⟶ webs Y) (b : webs Y ⟶ webs Z) => a ≫ b) h.agree
      h'.agree).trans ?_
    exact signs_comp (M := webs X) (N := webs Y) (K := webs Z) (a := fun i => (g i).sign)
      (b := fun i => (g' i).sign) (c := fun i => (g'' i).sign) (fun j => (g' j).sign_sq)
      (gradePart (fun i => (g i).2.1) (fun i => (g' i).2.1) (m.pullback l ψ.f))
      (gradePart (fun i => (g' i).2.1) (fun i => (g'' i).2.1) (l.pullback q ψ'.f))

/-- Changes of cuts with the same entries in both diagrams agree if they keep the weights. -/
theorem ofSameEntries {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {g : X.complex.X.ι → SweepWeight}
    {g' : Y.complex.X.ι → SweepWeight} (h : SameEntries m l φ.f ψ.f) (hg : Preserves g g' φ.f) :
    SweepAgreement m l φ ψ g g' := by
  have hf := hg.forget
  have back : m.pullback l ψ.f = FoamCat.forgetDegree.mapMat_.map φ.f := h
  refine ⟨fun i j hn => (congrArg Prod.fst (hf i j hn)).le, ?_, ?_⟩
  · rw [back]
    exact fun i j hn => (congrArg (fun w => w.2.1) (hf i j hn)).le
  · rw [back]
    funext i j
    by_cases hz : (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j = 0
    · simp only [gradePart, hz, ite_self, smul_zero]
    · simp only [gradePart, hf i j hz, ite_true, SweepWeight.sign_sq, one_smul]

/-- The weight of a placed resolution. -/
def placedWeight (K : DiagramContext P k B C) (X : Diagram P k B)
    (a : K.SpectatorState → SweepWeight) (g : X.complex.X.ι → SweepWeight)
    (i : (K.plug X).complex.X.ι) : SweepWeight :=
  a (K.spectatorState X i) + g (K.localState X i)

/-- The agreement in matched exteriors. -/
theorem place {X X' Y Y' : Diagram P k B} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {g : X.complex.X.ι → SweepWeight}
    {g' : Y.complex.X.ι → SweepWeight} (c : SweepAgreement m l φ ψ g g')
    {K K' : DiagramContext P k B C} (κ : K.Match K') (a : K.SpectatorState → SweepWeight) :
    SweepAgreement (κ.plug m) (κ.plug l) (K.map φ) (K'.map ψ) (placedWeight K X a g)
      (placedWeight K Y a g') := by
  refine ⟨fun i j hn => ?_, fun i j hn => ?_, funext fun i => funext fun j => ?_⟩
  · exact (filtered_of_forget c.front_filtered).placed (H := K) (fun v => (a v).1) i j fun hz =>
      hn ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))
  · have e : K.spectatorState X i = K.spectatorState Y j := by
      by_contra e
      exact hn (back_eq_zero m l κ fun u => (e u).elim)
    exact add_le_add (congrArg (fun v => (a v).2.1) e).le
      (c.back_filtered _ _ fun hz => hn (back_eq_zero m l κ fun _ => hz))
  · refine (placed_sign m l κ _ (fun i j => ?_) c.agree (fun v => (a v).1) (fun v => (a v).2.1)
      i j).trans ?_
    · rw [mul_mul_mul_comm, SweepWeight.sign_sq, SweepWeight.sign_sq, one_mul]
    by_cases e : K.spectatorState X i = K.spectatorState Y j
    · refine congrArg (· • _) ?_
      simp only [placedWeight, SweepWeight.sign_add, e]
      linear_combination -((g (K.localState X i)).sign * (g' (K.localState Y j)).sign) *
        (a (K.spectatorState Y j)).sign_sq
    · have z := back_eq_zero m l κ (ψ := ψ) (i := i) (j := j) fun u => (e u).elim
      simp only [gradePart, z, ite_self, smul_zero]

end SweepAgreement

end ExoticS4.Gl2.Tangle.SweepAround
