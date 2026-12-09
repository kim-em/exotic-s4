/- The component of an RIII map at the parallel resolution. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientMatching
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3HomotopyObstruction
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ReverseMove
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedNormalization

/-!
# The component at the parallel resolution

The RIII maps of the sweep are normalized at the parallel resolution (MWW lines 612–621). This
component depends only on the homotopy class. A homotopy would change it through a resolution with
one turnback, and there is no foam of negative degree between webs without circles.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory ReidemeisterThree SweepCoefficients
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- There is no foam of negative degree between resolutions without circles. -/
theorem resolution_hom_eq_zero {w w' : Bool} {x y : SweepResolution} (hx : x ≠ circleResolution)
    (hy : y ≠ circleResolution) {n m : ℤ} (h : m < n)
    (f : (⟨Arcs, resolution w x.1.1 x.1.2 x.2, n⟩ : FoamCat P k (Fin 3)) ⟶
      ⟨Arcs, resolution w' y.1.1 y.1.2 y.2, m⟩) : f = 0 := by
  let u := eqToIso (matchingWeb_obj w x n) ≪≫ matchingCylinder (P := P) (k := k) w x hx n
  let v := eqToIso (matchingWeb_obj w' y m) ≪≫ matchingCylinder (P := P) (k := k) w' y hy m
  have hz := negative_matching_hom_zero _ _ n m h (u.hom ≫ f ≫ v.inv)
  exact (cancel_epi u.hom).mp ((cancel_mono v.inv).mp
    (by simpa only [Category.assoc, Limits.comp_zero, Limits.zero_comp] using hz))

/-- The resolution in which every crossing is replaced by parallel strands. -/
def parallelIndex (w p q r : Bool) : (signedWord (P := P) (k := k) w p q r).complex.X.ι :=
  sweepResolutionIndex w p q r ((false, false), false)

theorem parallelIndex_deg (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.deg (parallelIndex w p q r) = 0 := by
  refine (signedIndex_deg w p q r _ _ _).trans ?_
  cases p <;> cases q <;> cases r <;> rfl

/-- The resolution with a circle does not have degree `1` or `-1`. -/
theorem ne_circle_of_deg (w p q r : Bool) {x : SweepResolution} {n : ℤ}
    (h : (signedWord (P := P) (k := k) w p q r).complex.deg (sweepResolutionIndex w p q r x) = n)
    (hn : n = 1 ∨ n = -1) : x ≠ circleResolution := by
  rintro rfl
  have h' := (signedIndex_deg (P := P) (k := k) w p q r _ _ _).symm.trans h
  subst h'
  revert hn
  cases p <;> cases q <;> cases r <;> decide

private theorem hom_eq_zero {w p q r w' p' q' r' : Bool} {x y : SweepResolution}
    (hx : x ≠ circleResolution) (hy : y ≠ circleResolution)
    (h : (signedWord (P := P) (k := k) w' p' q' r').complex.deg
        (sweepResolutionIndex w' p' q' r' y) <
      (signedWord (P := P) (k := k) w p q r).complex.deg (sweepResolutionIndex w p q r x))
    (f : (signedWord (P := P) (k := k) w p q r).complex.X.X (sweepResolutionIndex w p q r x) ⟶
      (signedWord w' p' q' r').complex.X.X (sweepResolutionIndex w' p' q' r' y)) : f = 0 := by
  let u := eqToIso (sweepResolutionIndex_obj (P := P) (k := k) w p q r x)
  let v := eqToIso (sweepResolutionIndex_obj (P := P) (k := k) w' p' q' r' y)
  have hz := resolution_hom_eq_zero hx hy h (u.inv ≫ f ≫ v.hom)
  exact (cancel_epi u.inv).mp ((cancel_mono v.hom).mp
    (by simpa only [Category.assoc, Limits.comp_zero, Limits.zero_comp] using hz))

/-- The component at the parallel resolution depends only on the homotopy class. -/
theorem parallel_homotopic {w p q r w' p' q' r' : Bool}
    {φ ψ : (signedWord (P := P) (k := k) w p q r).complex ⟶ (signedWord w' p' q' r').complex}
    (h : Cx.Homotopic φ ψ) : φ.f (parallelIndex w p q r) (parallelIndex w' p' q' r') =
      ψ.f (parallelIndex w p q r) (parallelIndex w' p' q' r') := by
  obtain ⟨h⟩ := h
  have hc : ((false, false), false) ≠ circleResolution := by decide
  have h₁ (t) : (signedWord (P := P) (k := k) w p q r).complex.d (parallelIndex w p q r) t ≫
      h.h t (parallelIndex w' p' q' r') = 0 := by
    by_contra hn
    have hd := (signedWord (P := P) (k := k) w p q r).complex.d_deg _ _ fun hz =>
      hn ((congrArg (· ≫ _) hz).trans Limits.zero_comp)
    obtain ⟨x, rfl⟩ := (sweepResolutionIndex_bijective (P := P) (k := k) w p q r).surjective t
    rw [parallelIndex_deg, zero_add] at hd
    refine hn ((congrArg (_ ≫ ·) (hom_eq_zero (ne_circle_of_deg w p q r hd (.inl rfl)) hc ?_
      (h.h _ _))).trans Limits.comp_zero)
    exact (parallelIndex_deg w' p' q' r').trans_lt (hd ▸ one_pos)
  have h₂ (t) : h.h (parallelIndex w p q r) t ≫
      (signedWord (P := P) (k := k) w' p' q' r').complex.d t (parallelIndex w' p' q' r') = 0 := by
    by_contra hn
    have hd := (signedWord (P := P) (k := k) w' p' q' r').complex.d_deg _ _ fun hz =>
      hn ((congrArg (_ ≫ ·) hz).trans Limits.comp_zero)
    obtain ⟨x, rfl⟩ := (sweepResolutionIndex_bijective (P := P) (k := k) w' p' q' r').surjective t
    rw [parallelIndex_deg] at hd
    have hd' := (eq_neg_of_add_eq_zero_left hd.symm)
    refine hn ((congrArg (· ≫ _) (hom_eq_zero hc (ne_circle_of_deg w' p' q' r' hd' (.inr rfl)) ?_
      (h.h _ _))).trans Limits.zero_comp)
    exact (hd'.trans_lt neg_one_lt_zero).trans_eq
      (parallelIndex_deg (P := P) (k := k) w p q r).symm
  have e := congrFun (congrFun h.eq (parallelIndex w p q r)) (parallelIndex w' p' q' r')
  simpa only [Mat_.add_apply, Mat_.comp_apply, h₁, h₂, Finset.sum_const_zero, zero_add] using e

section Normalized
open MovieTool

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- An admissible colouring of the parallel strands is determined by the outgoing ends. -/
theorem oriented_colouring {σ : Arcs → Bool}
    (h : (R3Input.orientedObject (P := P) (k := k)).web.Adm σ) :
    R3Input.orientedState ((R3Input.orientedObject (P := P) (k := k)).web.bdOut σ) = σ := by
  have hn (p : Arcs) (hp : ∀ c : Fin 3, (if c = 2 then .inr c else .inl (.inl c)) ≠ p) :
      σ (successor true false false false p) = σ p := by
    rw [← resolution_next]
    exact h p fun ⟨c, hc⟩ => hp c ((resolution_out true false false false c).symm.trans hc)
  have ho (c : Fin 3) : (R3Input.orientedObject (P := P) (k := k)).web.bdOut σ c =
      σ (if c = 2 then .inr c else .inl (.inl c)) :=
    congrArg σ (resolution_out true false false false c)
  have a₀ := hn (.inl (.inr 0)) (by decide)
  have a₁ := hn (.inl (.inr 1)) (by decide)
  have b₀ := hn (.inr 0) (by decide)
  have b₁ := hn (.inr 1) (by decide)
  have a₂ := hn (.inl (.inl 2)) (by decide)
  have b₂ := hn (.inl (.inr 2)) (by decide)
  funext p
  rcases p with ((c | c) | c) <;> refine (ho c).trans ?_ <;> fin_cases c
  exacts [rfl, rfl, b₂.trans a₂, a₀, a₁, b₂, a₀.trans b₀, a₁.trans b₁, rfl]

/-- A foam on the parallel strands with coefficient one at every colouring is the identity. -/
theorem oriented_eq_id {f : R3Input.orientedObject (P := P) (k := k) ⟶ R3Input.orientedObject}
    (h : ∀ σ, f.val (R3Input.orientedState σ) (R3Input.orientedState σ) = 1) : f = 𝟙 _ := by
  refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  refine Eq.trans ?_ (Matrix.diagonal_apply ..).symm
  by_cases ha : (R3Input.orientedObject (P := P) (k := k)).web.Adm σ
  · by_cases e : σ = τ
    · subst e
      rw [ite_eq_left rfl, Web.chi_pos ha]
      have c := h ((R3Input.orientedObject (P := P) (k := k)).web.bdOut σ)
      rwa [oriented_colouring ha] at c
    · rw [ite_eq_right e]
      by_contra hn
      obtain ⟨_, hτ, hb, _⟩ := f.property.supported σ τ hn
      exact e ((oriented_colouring ha).symm.trans
        ((congrArg R3Input.orientedState hb).trans (oriented_colouring hτ)))
  · rw [Web.chi_neg ha, ite_self]
    by_contra hn
    exact ha (f.property.supported σ τ hn).1

private theorem entry_val {K L : Cx (FoamCat P k (Fin 3))} (F : K ⟶ L) {i i' : K.X.ι}
    {j j' : L.X.ι} (hi : i = i') (hj : j = j') {W V W' V' : Web (Fin 3) Arcs} {n m n' m' : ℤ}
    (hX : K.X.X i = ⟨Arcs, W, n⟩) (hY : L.X.X j = ⟨Arcs, V, m⟩) (hX' : K.X.X i' = ⟨Arcs, W', n'⟩)
    (hY' : L.X.X j' = ⟨Arcs, V', m'⟩) (σ τ : Arcs → Bool) :
    (F.f i j).val (σ ∘ Equiv.cast (congrArg FoamCat.E hX))
        (τ ∘ Equiv.cast (congrArg FoamCat.E hY)) =
      (eqToHom hX'.symm ≫ F.f i' j' ≫ eqToHom hY').val σ τ := by
  subst hi hj
  generalize F.f i j = f at *
  generalize K.X.X i = X at *
  generalize L.X.X j = Y at *
  subst hX hY
  cases hX'
  cases hY'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem left_index (p q r : Bool) : sweepResolutionIndex (P := P) (k := k) true p q r
    ((false, false), false) = R3Input.leftOriented p q r := by
  cases p <;> cases q <;> cases r <;> rfl

private theorem right_index (p q r : Bool) : sweepResolutionIndex (P := P) (k := k) false r q p
    ((false, false), false) = R3Input.rightOriented p q r := by
  cases p <;> cases q <;> cases r <;> rfl

/-- The component of a map from `212` to `121` at the parallel resolution. -/
theorem sweepResolutionEntry_parallel (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) :
    sweepResolutionEntry s r F ((false, false), false) ((false, false), false) =
      (R3Input.backwardEntry (p := r) (q := s) (r := s) F).val :=
  funext fun σ => funext fun τ => entry_val F (right_index r s s) (left_index r s s)
    (sweepResolutionIndex_obj false s s r _) (sweepResolutionIndex_obj true r s s _)
    (R3Input.right_oriented_obj r s s) (R3Input.left_oriented_obj r s s) σ τ

/-- The component of a map from `121` to `212` at the parallel resolution. -/
theorem reverseEntry_parallel (s r : Bool)
    (F : (signedWord (P := P) (k := k) true r s s).complex ⟶
      (signedWord false s s r).complex) :
    reverseEntry s r F ((false, false), false) ((false, false), false) =
      (R3Input.forwardEntry (p := r) (q := s) (r := s) F).val :=
  funext fun σ => funext fun τ => entry_val F (left_index r s s) (right_index r s s)
    (sweepResolutionIndex_obj true r s s _) (sweepResolutionIndex_obj false s s r _)
    (R3Input.left_oriented_obj r s s) (R3Input.right_oriented_obj r s s) σ τ

/-- A map from `212` to `121` in the homotopy class of a normalized equivalence is the identity at
the parallel resolution (MWW lines 612–621). -/
theorem parallel_of_homotopic_inv {s r : Bool}
    {e : Cx.HEquiv (R3Input.leftSigned (P := P) (k := k) r s s).complex
      (R3Input.rightSigned r s s).complex} (he : R3Input.OrientedNormalization e)
    {F : (signedWord (P := P) (k := k) false s s r).complex ⟶ (signedWord true r s s).complex}
    (h : Cx.Homotopic F e.inv) :
    sweepResolutionEntry s r F ((false, false), false) ((false, false), false) =
      (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val := by
  have hF := parallel_homotopic (w := false) (p := s) (q := s) (r := r) (w' := true) (p' := r)
    (q' := s) (r' := s) h
  rw [sweepResolutionEntry_parallel, ← oriented_eq_id he.2]
  unfold parallelIndex at hF
  rw [right_index r s s, left_index r s s] at hF
  exact congrArg Subtype.val (congrArg (fun f =>
    eqToHom (R3Input.right_oriented_obj (P := P) (k := k) r s s).symm ≫ f ≫
      eqToHom (R3Input.left_oriented_obj r s s)) hF)

/-- A map from `121` to `212` in the homotopy class of a normalized equivalence is the identity at
the parallel resolution. -/
theorem parallel_of_homotopic_hom {s r : Bool}
    {e : Cx.HEquiv (R3Input.leftSigned (P := P) (k := k) r s s).complex
      (R3Input.rightSigned r s s).complex} (he : R3Input.OrientedNormalization e)
    {F : (signedWord (P := P) (k := k) true r s s).complex ⟶ (signedWord false s s r).complex}
    (h : Cx.Homotopic F e.hom) :
    reverseEntry s r F ((false, false), false) ((false, false), false) =
      (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val := by
  have hF := parallel_homotopic (w := true) (p := r) (q := s) (r := s) (w' := false) (p' := s)
    (q' := s) (r' := r) h
  rw [reverseEntry_parallel, ← oriented_eq_id he.1]
  unfold parallelIndex at hF
  rw [right_index r s s, left_index r s s] at hF
  exact congrArg Subtype.val (congrArg (fun f =>
    eqToHom (R3Input.left_oriented_obj (P := P) (k := k) r s s).symm ≫ f ≫
      eqToHom (R3Input.right_oriented_obj r s s)) hF)

end Normalized

end ExoticS4.Gl2.Tangle.SweepAround
