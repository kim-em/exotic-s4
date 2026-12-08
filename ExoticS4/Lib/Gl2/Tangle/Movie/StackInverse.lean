/- Cancellation of opposite braid crossings in both orders (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Target
public import ExoticS4.Lib.Gl2.Tangle.Dual
public import ExoticS4.Lib.Gl2.Tangle.CxDual
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6PairRecut

/-!
# Opposite braid crossings are inverse under stacking

The parallel R2 equivalence cancels a positive crossing followed by a negative one. Duality
exchanges the two signs and keeps the order of the factors, so it cancels a negative crossing
followed by a positive one.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory MovieTool Movie.MM6 ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The parallel R2 equivalence at the level of diagrams. -/
def bigonEquiv : Cx.HEquiv (parallelBigon (P := P) (k := k)).complex
    (r2Strands (P := P) (k := k)).complex := FoamCat.RII.Parallel.equiv (P := P) (k := k)

/-- A positive braid crossing followed by the negative crossing at the same site cancels. -/
def positiveNegative (front : Bool) : Cx.HEquiv
    (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex
    (Diagram.flat (strands (P := P) (k := k))).complex :=
  ((Cx.HEquiv.ofIso (pairRecut front).iso.symm).trans
    ((pairDisk front).mapHEquiv bigonEquiv)).trans
      (Cx.HEquiv.ofIso (diskStrandsRecut front).iso)

/-- The arcs of a resolved crossing and of the dual resolution of the opposite crossing. -/
def flipLabels (front positive i : Bool) :
    ((braidCrossing (P := P) (k := k) front positive).complex.X.X
        (braidIndex front positive i)).E ≃
      ((braidCrossing (P := P) (k := k) front (!positive)).complex.X.X
        (braidIndex front (!positive) (!i))).E :=
  match front, positive, i with
  | true, true, true => Equiv.refl (Fin 3)
  | true, true, false => Equiv.refl (Fin 3)
  | true, false, true => Equiv.refl (Fin 3)
  | true, false, false => Equiv.refl (Fin 3)
  | false, true, true => Equiv.refl (Fin 3)
  | false, true, false => Equiv.refl (Fin 3)
  | false, false, true => Equiv.refl (Fin 3)
  | false, false, false => Equiv.refl (Fin 3)

omit [Invertible (2 : R)] in
private theorem saddle_flip (W V : Web (Fin 3) (Fin 3)) (hW : ∀ σ, W.Adm σ) (hV : ∀ σ, V.Adm σ)
    (a b : Fin 3) (σ τ : Fin 3 → Bool) : W.saddleMat P a b σ τ = V.saddleMat P a b τ σ := by
  by_cases h : σ = τ
  · subst h
    simp only [Web.saddleMat, Matrix.diagonal_apply_eq, hW, hV]
  · rw [Web.saddleMat, Web.saddleMat, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

omit [Invertible (2 : R)] in
private theorem proj_flip (W V : Web (Fin 3) (Fin 3)) (hW : ∀ σ, W.Adm σ) (hV : ∀ σ, V.Adm σ)
    (σ τ : Fin 3 → Bool) : (W.proj σ τ : R) = V.proj τ σ := by
  by_cases h : σ = τ
  · subst h
    rw [Web.proj_apply_self, Web.proj_apply_self, Web.chi_pos (hW σ), Web.chi_pos (hV σ)]
  · rw [Web.proj_apply_ne _ h, Web.proj_apply_ne _ (Ne.symm h)]

/-- A matrix entry of the opposite crossing is the transposed entry of the crossing. -/
private def FlipEntry (front positive i i' : Bool)
    (f : (braidCrossing (P := P) (k := k) front positive).complex.X.X
        (braidIndex front positive i') ⟶
      (braidCrossing (P := P) (k := k) front positive).complex.X.X (braidIndex front positive i))
    (g : (braidCrossing (P := P) (k := k) front (!positive)).complex.X.X
        (braidIndex front (!positive) (!i)) ⟶
      (braidCrossing (P := P) (k := k) front (!positive)).complex.X.X
        (braidIndex front (!positive) (!i'))) : Prop :=
  ∀ σ τ, g.val (σ ∘ (flipLabels (P := P) (k := k) front positive i).symm)
    (τ ∘ (flipLabels (P := P) (k := k) front positive i').symm) = f.val τ σ

private theorem flipEntry_d (front positive i i' : Bool) :
    FlipEntry (P := P) (k := k) front positive i i'
      ((braidCrossing front positive).complex.d _ _)
      ((braidCrossing front (!positive)).complex.d _ _) := by
  intro σ τ
  cases i <;> cases i'
  case true.false =>
    cases front <;> cases positive
    · exact saddle_flip (secondTurnback (P := P) (k := k)).web
        (strands (P := P) (k := k)).web (cut_adm _ rfl) (cut_adm _ rfl) 1 2 _ _
    · exact saddle_flip (strands (P := P) (k := k)).web
        (secondTurnback (P := P) (k := k)).web (cut_adm _ rfl) (cut_adm _ rfl) 1 2 _ _
    · exact saddle_flip (firstTurnback (P := P) (k := k)).web
        (strands (P := P) (k := k)).web (cut_adm _ rfl) (cut_adm _ rfl) 0 2 _ _
    · exact saddle_flip (strands (P := P) (k := k)).web
        (firstTurnback (P := P) (k := k)).web (cut_adm _ rfl) (cut_adm _ rfl) 0 2 _ _
  all_goals
    cases front <;> cases positive <;> rfl

private theorem flipEntry_id (front positive i i' : Bool) :
    FlipEntry (P := P) (k := k) front positive i i'
      ((𝟙 (braidCrossing (P := P) (k := k) front positive).complex.X :
        (braidCrossing front positive).complex.X ⟶ (braidCrossing front positive).complex.X) _ _)
      ((𝟙 (braidCrossing (P := P) (k := k) front (!positive)).complex.X :
        (braidCrossing front (!positive)).complex.X ⟶
          (braidCrossing front (!positive)).complex.X) _ _) := by
  intro σ τ
  by_cases h : i = i'
  · subst h
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    cases i <;> cases front <;> cases positive
    · exact proj_flip ((secondTurnback (P := P) (k := k)).web.surgery
        (1 : Fin 3) (2 : Fin 3))
        (strands (P := P) (k := k)).web
        (cut_adm _ rfl) (cut_adm _ rfl) _ _
    · exact proj_flip ((strands (P := P) (k := k)).web.surgery
        (1 : Fin 3) (2 : Fin 3))
        (secondTurnback (P := P) (k := k)).web
        (cut_adm _ rfl) (cut_adm _ rfl) _ _
    · exact proj_flip ((firstTurnback (P := P) (k := k)).web.surgery
        (0 : Fin 3) (2 : Fin 3))
        (strands (P := P) (k := k)).web
        (cut_adm _ rfl) (cut_adm _ rfl) _ _
    · exact proj_flip ((strands (P := P) (k := k)).web.surgery
        (0 : Fin 3) (2 : Fin 3))
        (firstTurnback (P := P) (k := k)).web
        (cut_adm _ rfl) (cut_adm _ rfl) _ _
    · exact proj_flip (secondTurnback (P := P) (k := k)).web
        ((strands (P := P) (k := k)).web.surgery
        (1 : Fin 3) (2 : Fin 3))
        (cut_adm _ rfl) (cut_adm _ rfl) _ _
    · exact proj_flip (strands (P := P) (k := k)).web
        ((secondTurnback (P := P) (k := k)).web.surgery
        (1 : Fin 3) (2 : Fin 3))
        (cut_adm _ rfl) (cut_adm _ rfl) _ _
    · exact proj_flip (firstTurnback (P := P) (k := k)).web
        ((strands (P := P) (k := k)).web.surgery
        (0 : Fin 3) (2 : Fin 3))
        (cut_adm _ rfl) (cut_adm _ rfl) _ _
    · exact proj_flip (strands (P := P) (k := k)).web
        ((firstTurnback (P := P) (k := k)).web.surgery
        (0 : Fin 3) (2 : Fin 3))
        (cut_adm _ rfl) (cut_adm _ rfl) _ _
  · have h₁ : braidIndex (P := P) (k := k) front positive i' ≠ braidIndex front positive i := by
      cases front <;> cases positive <;> exact Ne.symm h
    have h₂ : braidIndex (P := P) (k := k) front (!positive) (!i) ≠
        braidIndex front (!positive) (!i') := by
      cases front <;> cases positive <;> exact fun hn => h (Bool.not_inj hn)
    rw [Mat_.id_apply_of_ne _ _ _ h₁, Mat_.id_apply_of_ne _ _ _ h₂]
    rfl

private theorem flip_degree (front positive i : Bool) :
    (braidCrossing (P := P) (k := k) front (!positive)).complex.deg
        (braidIndex front (!positive) (!i)) =
      -(braidCrossing (P := P) (k := k) front positive).complex.deg
        (braidIndex front positive i) := by
  cases front <;> cases positive <;> cases i <;> rfl

private theorem flipEntry_sgn (front positive i i' : Bool) :
    FlipEntry (P := P) (k := k) front positive i i'
      ((braidCrossing front positive).complex.sgn _ _)
      ((braidCrossing front (!positive)).complex.sgn _ _) := by
  intro σ τ
  by_cases h : i = i'
  · subst h
    have hi := flipEntry_id (P := P) (k := k) front positive i i σ τ
    simp only [Cx.sgn, flip_degree, Int.negOnePow_neg]
    rcases Int.even_or_odd ((braidCrossing (P := P) (k := k) front positive).complex.deg
      (braidIndex front positive i)) with hd | hd
    · simpa only [Int.negOnePow_even _ hd, one_smul] using hi
    · simp only [Int.negOnePow_odd _ hd, Units.neg_smul, one_smul]
      exact congrArg Neg.neg hi
  · have h₁ : braidIndex (P := P) (k := k) front positive i' ≠ braidIndex front positive i := by
      cases front <;> cases positive <;> exact Ne.symm h
    have h₂ : braidIndex (P := P) (k := k) front (!positive) (!i) ≠
        braidIndex front (!positive) (!i') := by
      cases front <;> cases positive <;> exact fun hn => h (Bool.not_inj hn)
    simp only [Cx.sgn, Mat_.id_apply_of_ne _ _ _ h₁, Mat_.id_apply_of_ne _ _ _ h₂, smul_zero]
    rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem flip_object {X Y X' Y' : FoamCat P k (Fin 3)} (front i j : Bool)
    (hX : X = ⟨Fin 3, smoothing front (!i), crossingDegree true i⟩)
    (hY : Y = ⟨Fin 3, smoothing front j, crossingDegree false j⟩)
    (hX' : X' = ⟨Fin 3, smoothing front (!i), crossingDegree false (!i)⟩)
    (hY' : Y' = ⟨Fin 3, smoothing front (!!j), crossingDegree true (!j)⟩) :
    FoamCat.dualObj (stackObject X Y) = stackObject X' Y' := by
  subst hX hY hX' hY'
  cases i <;> cases j <;> rfl

/-- The dual resolutions have the same webs and quantum shifts. -/
theorem flip_obj (front i j : Bool) :
    FoamCat.dualObj ((stack (braidCrossing (P := P) (k := k) front true)
      (braidCrossing front false)).complex.X.X
        (braidIndex front true i, braidIndex front false j)) =
    (stack (braidCrossing (P := P) (k := k) front false) (braidCrossing front true)).complex.X.X
      (braidIndex front false (!i), braidIndex front true (!j)) :=
  flip_object front i j (braidCrossing_obj front true i) (braidCrossing_obj front false j)
    (braidCrossing_obj front false (!i)) (braidCrossing_obj front true (!j))

private theorem flipLabels_heq (front positive i : Bool) :
    HEq (flipLabels (P := P) (k := k) front positive i) (Equiv.refl (Fin 3)) := by
  cases front <;> cases positive <;> cases i <;> rfl

private theorem flip_val {X Y X' Y' : FoamCat P k (Fin 3)} {W V W' V' : Web (Fin 3) (Fin 3)}
    {n m n' m' : ℤ} (e : X.E ≃ X'.E) (f : Y.E ≃ Y'.E) (hX : X = ⟨Fin 3, W, n⟩)
    (hY : Y = ⟨Fin 3, V, m⟩) (hX' : X' = ⟨Fin 3, W', n'⟩) (hY' : Y' = ⟨Fin 3, V', m'⟩)
    (he : HEq e (Equiv.refl (Fin 3))) (hf : HEq f (Equiv.refl (Fin 3)))
    (h : FoamCat.dualObj (stackObject X Y) = stackObject X' Y')
    (σ : X.E ⊕ Y.E → Bool) (τ : X'.E ⊕ Y'.E → Bool) :
    (eqToHom h).val σ τ = Web.chi ((stackWeb X.web Y.web).Adm σ ∧ τ ∘ Equiv.sumCongr e f = σ) := by
  subst hX hY hX' hY'
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hf
  have key {U U' : Web (Fin 3) (Fin 3 ⊕ Fin 3)} {a b : ℤ}
      (h : (⟨Fin 3 ⊕ Fin 3, U, a⟩ : FoamCat P k (Fin 3)) = ⟨Fin 3 ⊕ Fin 3, U', b⟩)
      (σ τ : Fin 3 ⊕ Fin 3 → Bool) : (eqToHom h).val σ τ = Web.chi (U.Adm σ ∧ τ = σ) := by
    cases h
    rw [eqToHom_refl, FoamCat.id_val]
    by_cases hs : τ = σ
    · subst hs
      rw [Web.proj_apply_self]
      exact Web.chi_congr (and_iff_left rfl).symm
    · rw [Web.proj_apply_ne _ (Ne.symm hs), Web.chi_neg fun hn => hs hn.2]
  refine (key h σ τ).trans (Web.chi_congr (and_congr_right fun _ => ?_))
  rw [Equiv.sumCongr_refl]
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem flip_adm {X Y X' Y' : FoamCat P k (Fin 3)} {W V W' V' : Web (Fin 3) (Fin 3)}
    {n m n' m' : ℤ} (e : X.E ≃ X'.E) (f : Y.E ≃ Y'.E) (hX : X = ⟨Fin 3, W, n⟩)
    (hY : Y = ⟨Fin 3, V, m⟩) (hX' : X' = ⟨Fin 3, W', n'⟩) (hY' : Y' = ⟨Fin 3, V', m'⟩)
    (he : HEq e (Equiv.refl (Fin 3))) (hf : HEq f (Equiv.refl (Fin 3))) (hW : W = W') (hV : V = V')
    (σ : X.E ⊕ Y.E → Bool) :
    (stackWeb X'.web Y'.web).Adm (σ ∘ (Equiv.sumCongr e f).symm) ↔
      (stackWeb X.web Y.web).Adm σ := by
  subst hX hY hX' hY' hW hV
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hf
  rw [Equiv.sumCongr_refl]
  rfl

/-- The transposed differential of one order is the differential of the other order. -/
private theorem flip_d (front i j i' j' : Bool)
    (σ : ((braidCrossing (P := P) (k := k) front true).complex.X.X (braidIndex front true i)).E ⊕
      ((braidCrossing (P := P) (k := k) front false).complex.X.X (braidIndex front false j)).E →
        Bool)
    (τ : ((braidCrossing (P := P) (k := k) front true).complex.X.X (braidIndex front true i')).E ⊕
      ((braidCrossing (P := P) (k := k) front false).complex.X.X (braidIndex front false j')).E →
        Bool)
    (hσ : Web.Adm (stackWeb
      ((braidCrossing (P := P) (k := k) front false).complex.X.X (braidIndex front false (!i))).web
      ((braidCrossing (P := P) (k := k) front true).complex.X.X (braidIndex front true (!j))).web)
      (σ ∘ (Equiv.sumCongr (flipLabels (P := P) (k := k) front true i)
          (flipLabels (P := P) (k := k) front false j)).symm))
    (hτ : Web.Adm (stackWeb
      ((braidCrossing (P := P) (k := k) front true).complex.X.X (braidIndex front true i')).web
      ((braidCrossing (P := P) (k := k) front false).complex.X.X (braidIndex front false j')).web)
      τ) :
    ((stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex.d
      (braidIndex front true i', braidIndex front false j')
      (braidIndex front true i, braidIndex front false j)).val τ σ =
    ((stack (braidCrossing (P := P) (k := k) front false) (braidCrossing front true)).complex.d
      (braidIndex front false (!i), braidIndex front true (!j))
      (braidIndex front false (!i'), braidIndex front true (!j'))).val
        (σ ∘ (Equiv.sumCongr (flipLabels (P := P) (k := k) front true i)
          (flipLabels (P := P) (k := k) front false j)).symm)
        (τ ∘ (Equiv.sumCongr (flipLabels (P := P) (k := k) front true i')
          (flipLabels (P := P) (k := k) front false j')).symm) := by
  refine (stack_d_entry (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)
    (braidIndex front true i', braidIndex front false j')
    (braidIndex front true i, braidIndex front false j) τ σ hτ).trans ?_
  refine Eq.trans ?_ (stack_d_entry (braidCrossing (P := P) (k := k) front false)
    (braidCrossing front true) (braidIndex front false (!i), braidIndex front true (!j))
    (braidIndex front false (!i'), braidIndex front true (!j')) _ _ hσ).symm
  unfold entry
  dsimp only
  exact congrArg₂ (· + ·)
    (congrArg₂ (· * ·) (flipEntry_d front true i i' (σ ∘ Sum.inl) (τ ∘ Sum.inl)).symm
      (flipEntry_id front false j j' (σ ∘ Sum.inr) (τ ∘ Sum.inr)).symm)
    (congrArg₂ (· * ·) (flipEntry_sgn front true i i' (σ ∘ Sum.inl) (τ ∘ Sum.inl)).symm
      (flipEntry_d front false j j' (σ ∘ Sum.inr) (τ ∘ Sum.inr)).symm)

/-- The identification of the dual resolutions commutes with the signed differentials. -/
theorem flip_edge (front i j i' j' : Bool) :
    FoamCat.dualMap ((stack (braidCrossing (P := P) (k := k) front true)
        (braidCrossing front false)).complex.d (braidIndex front true i', braidIndex front false j')
          (braidIndex front true i, braidIndex front false j)) ≫ eqToHom (flip_obj front i' j') =
      eqToHom (flip_obj front i j) ≫
        (stack (braidCrossing (P := P) (k := k) front false) (braidCrossing front true)).complex.d
          (braidIndex front false (!i), braidIndex front true (!j))
          (braidIndex front false (!i'), braidIndex front true (!j')) := by
  have hv (i j : Bool) := flip_val (flipLabels (P := P) (k := k) front true i)
    (flipLabels (P := P) (k := k) front false j) (braidCrossing_obj front true i)
    (braidCrossing_obj front false j) (braidCrossing_obj front false (!i))
    (braidCrossing_obj front true (!j)) (flipLabels_heq front true i) (flipLabels_heq front false j)
    (flip_obj front i j)
  have ha (i j : Bool) := flip_adm (flipLabels (P := P) (k := k) front true i)
    (flipLabels (P := P) (k := k) front false j) (braidCrossing_obj front true i)
    (braidCrossing_obj front false j) (braidCrossing_obj front false (!i))
    (braidCrossing_obj front true (!j)) (flipLabels_heq front true i) (flipLabels_heq front false j)
    rfl (congrArg (smoothing front) (Bool.not_not j).symm)
  let f := (stack (braidCrossing (P := P) (k := k) front true)
      (braidCrossing front false)).complex.d
    (braidIndex front true i', braidIndex front false j')
    (braidIndex front true i, braidIndex front false j)
  let g := (stack (braidCrossing (P := P) (k := k) front false)
      (braidCrossing front true)).complex.d
    (braidIndex front false (!i), braidIndex front true (!j))
    (braidIndex front false (!i'), braidIndex front true (!j'))
  refine relabel_comm
    (X := FoamCat.dualObj ((stack (braidCrossing (P := P) (k := k) front true)
        (braidCrossing front false)).complex.X.X
      (braidIndex front true i, braidIndex front false j)))
    (X' := FoamCat.dualObj ((stack (braidCrossing (P := P) (k := k) front true)
        (braidCrossing front false)).complex.X.X
      (braidIndex front true i', braidIndex front false j')))
    (Y := (stack (braidCrossing (P := P) (k := k) front false)
        (braidCrossing front true)).complex.X.X
      (braidIndex front false (!i), braidIndex front true (!j)))
    (Y' := (stack (braidCrossing (P := P) (k := k) front false)
        (braidCrossing front true)).complex.X.X
      (braidIndex front false (!i'), braidIndex front true (!j')))
    (Equiv.sumCongr (flipLabels (P := P) (k := k) front true i)
      (flipLabels (P := P) (k := k) front false j))
    (Equiv.sumCongr (flipLabels (P := P) (k := k) front true i')
      (flipLabels (P := P) (k := k) front false j'))
    (FoamCat.dualMap f) g _ _ (hv i j) (hv i' j') fun σ τ hσ => ?_
  by_cases hτ : (stackWeb
      ((braidCrossing (P := P) (k := k) front true).complex.X.X (braidIndex front true i')).web
      ((braidCrossing (P := P) (k := k) front false).complex.X.X
        (braidIndex front false j')).web).Adm τ
  · exact flip_d front i j i' j' σ τ ((ha i j σ).mpr hσ) hτ
  · have hf : f.val τ σ = 0 := not_not.mp fun hn => hτ (f.property.supported _ _ hn).1
    have hg : g.val (σ ∘ (Equiv.sumCongr (flipLabels (P := P) (k := k) front true i)
          (flipLabels (P := P) (k := k) front false j)).symm)
        (τ ∘ (Equiv.sumCongr (flipLabels (P := P) (k := k) front true i')
          (flipLabels (P := P) (k := k) front false j')).symm) = 0 :=
      not_not.mp fun hn => hτ ((ha i' j' τ).mp (g.property.supported _ _ hn).2.1)
    exact hf.trans hg.symm

/-- Exchange the two resolutions of each factor. -/
def flipVertex : Bool × Bool ≃ Bool × Bool := Equiv.prodCongr Equiv.boolNot Equiv.boolNot

/-- The dual of a positive crossing followed by a negative one is the negative crossing followed
by the positive one. -/
def flipRecut (front : Bool) : CubeRecut
    (Cx.dual FoamCat.dualFunctor
      (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex)
    (stack (braidCrossing (P := P) (k := k) front false) (braidCrossing front true)).complex :=
  match front with
  | true =>
    { vertex := flipVertex
      term := fun p => .identify (flip_obj true p.1 p.2)
      degree := fun p => by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
      edge := fun p q => flip_edge true p.1 p.2 q.1 q.2 }
  | false =>
    { vertex := flipVertex
      term := fun p => .identify (flip_obj false p.1 p.2)
      degree := fun p => by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
      edge := fun p q => flip_edge false p.1 p.2 q.1 q.2 }

/-- Three parallel strands are self-dual. -/
def strandsDual : CubeRecut
    (Cx.dual FoamCat.dualFunctor (Diagram.flat (strands (P := P) (k := k))).complex)
    (Diagram.flat (strands (P := P) (k := k))).complex where
  vertex := Equiv.refl _
  term _ := .identify (show FoamCat.dualObj (strands (P := P) (k := k)) = strands from rfl)
  degree _ := rfl
  edge _ _ := by
    have hd : (Cx.dual FoamCat.dualFunctor
        (Diagram.flat (strands (P := P) (k := k))).complex).d () () = 0 :=
      FoamCat.hom_ext Matrix.transpose_zero
    have he : (Diagram.flat (strands (P := P) (k := k))).complex.d () () = 0 := rfl
    exact (congrArg (· ≫ _) hd).trans (Limits.zero_comp.trans Limits.comp_zero.symm)

/-- A negative braid crossing followed by the positive crossing at the same site cancels. -/
def negativePositive (front : Bool) : Cx.HEquiv
    (stack (braidCrossing (P := P) (k := k) front false) (braidCrossing front true)).complex
    (Diagram.flat (strands (P := P) (k := k))).complex :=
  ((Cx.HEquiv.ofIso (flipRecut front).iso.symm).trans
    ((positiveNegative front).dual FoamCat.dualFunctor).symm).trans
      (Cx.HEquiv.ofIso strandsDual.iso)

end ExoticS4.Gl2.Tangle.ReidemeisterThree
