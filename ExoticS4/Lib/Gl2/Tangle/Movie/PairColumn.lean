/- The parallel entry of the R2 removals in MM6 (F l.1212–1232, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.UnitColumn
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6PairRecut

/-!
# Removing opposite crossings at distinct colours

When the two strands of a pair of opposite crossings have different colours, the correction term
of the R2 projection vanishes. The removal of the pair then has a unit column, at the resolution
of both crossings into parallel strands.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory MovieTool ReidemeisterThree Movie.MM6 ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- A composite vanishes at a state if its middle factor vanishes on the only contributing
column. -/
private theorem correction_zero {C : Type} {X Y Z W : FoamCat P k C} (b : X ⟶ Y) (e : Y ⟶ Z)
    (s : Z ⟶ W) {σ : W.E → Bool} {ρ : Z.E → Bool} (hs : ∀ υ, υ ≠ ρ → s.val υ σ = 0)
    (he : ∀ ξ, e.val ξ ρ = 0) (υ : X.E → Bool) : (-(b ≫ e) ≫ s).val υ σ = 0 := by
  change -(((b ≫ e) ≫ s).val υ σ) = 0
  rw [neg_eq_zero, FoamCat.comp_val, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ξ _ => ?_
  by_cases hξ : ξ = ρ
  · rw [hξ, FoamCat.comp_val, Matrix.mul_apply,
      Finset.sum_eq_zero fun ζ _ => by rw [he, mul_zero], zero_mul]
  · rw [hs ξ hξ, mul_zero]

/-- The R2 projection has a unit column at distinct colours. -/
theorem projection_column (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    UnitColumn (FoamCat.RII.Parallel.projection (P := P) (k := k)) (true, false)
      (FoamCat.RII.expandC σ) () σ := by
  have hi (υ : Bool ⊕ Bool → Bool) :
      (FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).inv.val υ σ =
        Web.chi (υ = FoamCat.RII.expandC σ) := by
    rw [MovieMove.MM9.parallel_survivor_inv_val]
    exact FoamCat.RII.isoC_inv_apply υ σ
  refine ⟨(hi _).trans (Web.chi_pos rfl), ?_⟩
  rintro ⟨_ | _, _ | _⟩ υ hn
  · exact (hn rfl).elim
  · exact (hn (correction_zero FoamCat.RII.betaActual FoamCat.RII.edgePB
      FoamCat.RII.Parallel.survivorIso.inv (ρ := FoamCat.RII.expandC σ)
      (fun ρ hρ => (hi ρ).trans (Web.chi_neg hρ))
      (MovieMove.MM9.parallel_entry_column_zero σ hσ) υ)).elim
  · have h : υ = FoamCat.RII.expandC σ := by
      by_contra h₀
      exact hn ((hi υ).trans (Web.chi_neg h₀))
    rw [h]
  · exact (hn rfl).elim

/-- The web of a two-strand diagram beside the spare strand. -/
def besideWeb {E : Type} (front : Bool) (W : Web Bool E) : Web (Fin 3) (E ⊕ Unit) :=
  ((W.reglue (Equiv.swap false true)).tensor
    ⟨1, Function.Embedding.refl Unit⟩).reindex (pairBoundary front)

/-- Unit columns are preserved by a spare strand. -/
theorem UnitColumn.disk (front : Bool) {X Y : Diagram P k Bool} {φ : X.complex ⟶ Y.complex}
    {i : X.complex.X.ι} {j : Y.complex.X.ι} {σ : (X.complex.X.X i).E → Bool}
    {τ : (Y.complex.X.X j).E → Bool} (h : UnitColumn φ i σ j τ) (s : Unit → Bool)
    (ha : (besideWeb front (X.complex.X.X i).web).Adm (Sum.elim σ s)) :
    UnitColumn ((pairDisk front).map φ) (i, ()) (Sum.elim σ s) (j, ()) (Sum.elim τ s) := by
  let w : FoamCat P k Unit := ⟨Unit, ⟨1, Function.Embedding.refl _⟩, 0⟩
  have hw (u : Unit → Bool) : w.web.Adm u := fun p hp => (hp ⟨p, rfl⟩).elim
  have hi := UnitColumn.id (Cx.single w 0) () s (hw s)
  have key (t : X.complex.X.ι) (υ : (X.complex.X.X t).E ⊕ Unit → Bool)
      (hυ : (besideWeb front (X.complex.X.X t).web).Adm υ) :
      (((pairDisk front).map φ).f (t, ()) (j, ())).val υ (Sum.elim τ s) =
        (φ.f t j).val (υ ∘ Sum.inl) τ *
          ((𝟙 (Cx.single w 0) : Cx.single w 0 ⟶ _).f () ()).val (υ ∘ Sum.inr) s := by
    open scoped Web in
    change ((besideWeb front (X.complex.X.X t).web).proj ⬝ Web.tmul (φ.f t j).val
      ((𝟙 (Cx.single w 0) : Cx.single w 0 ⟶ _).f () ()).val) υ (Sum.elim τ s) = _
    rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos hυ, one_mul]
    rfl
  refine ⟨(key i _ ha).trans ((congrArg₂ (· * ·) h.one hi.one).trans (one_mul 1)), ?_⟩
  rintro ⟨t, ⟨⟩⟩ υ hn
  have hs := ((((pairDisk front).map φ).f (t, ()) (j, ())).property.supported _ _ hn).1
  have hm := mt ((key t υ hs).trans ·) hn
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj (h.unique t (υ ∘ Sum.inl) fun h₀ =>
    hm ((congrArg (· * _) h₀).trans (zero_mul _)))
  obtain ⟨_, h₂⟩ := Sigma.mk.inj (hi.unique () (υ ∘ Sum.inr) fun h₀ =>
    hm ((congrArg (_ * ·) h₀).trans (mul_zero _)))
  rw [← eq_of_heq h₁, ← eq_of_heq h₂]
  exact congrArg _ (Sum.elim_comp_inl_inr υ).symm

/-- The colours of the two strands of a pair at the given site. -/
def pairColours (front : Bool) (σ : Fin 3 → Bool) : Bool → Bool :=
  fun b => σ (diskStrandLabels front (.inl b))

/-- The colour of the spare strand. -/
def spareColour (front : Bool) (σ : Fin 3 → Bool) : Unit → Bool := fun _ => σ (pairArc front true)

private theorem strands_adm {E : Type} (W : Web (Fin 3) E) (h : Function.Surjective W.out)
    (σ : E → Bool) : W.Adm σ := fun p hp => (hp (h p)).elim

/-- Relabelling the crossingless disk has a unit column at every colouring. -/
theorem diskStrands_column (front : Bool) (σ : Fin 3 → Bool) :
    UnitColumn (diskStrandsRecut (P := P) (k := k) front).iso.hom ((), ())
      (Sum.elim (pairColours front σ) (spareColour front σ)) () σ := by
  have hc : σ ∘ diskStrandLabels front =
      Sum.elim (pairColours front σ) (spareColour front σ) := by
    funext x
    rcases x with b | ⟨⟩ <;> rfl
  have hv (υ : Bool ⊕ Unit → Bool) :
      ((diskStrandsRecut (P := P) (k := k) front).term ((), ())).iso.hom.val υ σ =
        Web.chi ((diskStrandsWeb front).Adm υ ∧ σ ∘ diskStrandLabels front = υ) := by
    have h := relabel_val (P := P) (k := k) (diskStrandLabels front) (W := diskStrandsWeb front)
      (n := 0 + 0) rfl (diskStrands_object front) rfl υ σ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  have ha : (diskStrandsWeb front).Adm (σ ∘ diskStrandLabels front) := by
    rw [← Web.relabel_adm, diskStrands_web]
    exact strands_adm _ (fun p => ⟨p, rfl⟩) σ
  refine UnitColumn.recut (diskStrandsRecut (P := P) (k := k) front) ((), ()) ?_ fun υ hn => ?_
  · exact (hv _).trans (Web.chi_pos ⟨hc ▸ ha, hc⟩)
  · by_contra h₀
    exact hn ((hv υ).trans (Web.chi_neg fun h => h₀ (h.2.symm.trans hc)))

/-- The state of the bigon beside its spare strand which gives parallel strands coloured `σ`. -/
def bigonState (front : Bool) (σ : Fin 3 → Bool) : (Bool ⊕ Bool) ⊕ Unit → Bool :=
  Sum.elim (FoamCat.RII.expandC (pairColours front σ)) (spareColour front σ)

private theorem bigonState_labels (front : Bool) (σ : Fin 3 → Bool) :
    Sum.elim σ σ ∘ pairLabels front =
      Web.extend (bigonState front σ (.inr ())) (bigonState front σ) := by
  funext x
  rcases x with _ | ((b | b) | ⟨⟩) <;> (try cases b) <;> cases front <;> rfl

private theorem bigonState_adm (front : Bool) (σ : Fin 3 → Bool) :
    (pairDiskWeb front true false).Adm (bigonState front σ) := by
  have hs : Through (smoothing front false) σ σ := by
    cases front <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
  have h : (pairStackWeb front true false).Adm (Sum.elim σ σ) := (hs.stack hs).adm
  rw [← pair_web, Web.relabel_adm, bigonState_labels] at h
  exact ((Web.subdivide_adm _ _ _).mp h).1

private theorem bigon_adm (front : Bool) (σ : Fin 3 → Bool) :
    (diskWeb front
      ((pairCrossing (P := P) (k := k) true).complex.X.X (pairIndex true true)).web
      ((pairCrossing (P := P) (k := k) false).complex.X.X (pairIndex false false)).web).Adm
        (bigonState front σ) := by
  have hw : (Web.smoothing true).surgery false true = Web.smoothing false :=
    Web.ext (Equiv.swap_mul_self false true) rfl
  exact (congrArg (fun W : Web Bool Bool =>
    (diskWeb front W (Web.smoothing true)).Adm (bigonState front σ)) hw).mpr
      (bigonState_adm front σ)

/-- Colour the parallel resolution of a braid crossing strand by strand. -/
def crossingState (front positive : Bool) (σ : Fin 3 → Bool) :
    ((braidCrossing (P := P) (k := k) front positive).complex.X.X
      (braidIndex front positive positive)).E → Bool :=
  match front, positive with
  | true, true => σ
  | true, false => σ
  | false, true => σ
  | false, false => σ

/-- The parallel resolution of a braid crossing consists of three strands. -/
theorem crossing_through (front positive : Bool) (σ : Fin 3 → Bool) :
    Through ((braidCrossing (P := P) (k := k) front positive).complex.X.X
      (braidIndex front positive positive)).web (crossingState front positive σ) σ := by
  cases front <;> cases positive
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun p => congrArg σ (DFunLike.congr_fun (Equiv.swap_mul_self (1 : Fin 3) 2) p),
      fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun p => congrArg σ (DFunLike.congr_fun (Equiv.swap_mul_self (0 : Fin 3) 2) p),
      fun _ => rfl⟩

/-- Colour the parallel resolution of two opposite crossings strand by strand. -/
def pairState (front : Bool) (σ : Fin 3 → Bool) :
    ((stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex.X.X
      (braidIndex front true true, braidIndex front false false)).E → Bool :=
  Sum.elim (crossingState (P := P) (k := k) front true σ)
    (crossingState (P := P) (k := k) front false σ)

private theorem pairState_labels (front : Bool) (σ : Fin 3 → Bool) :
    pairState (P := P) (k := k) front σ ∘
      joinLabels (leafLabels (P := P) (k := k) front true true)
        (leafLabels (P := P) (k := k) front false false) =
      Web.extend (bigonState front σ (.inr ())) (bigonState front σ) := by
  cases front
  all_goals
    funext x
    rcases x with _ | ((b | b) | ⟨⟩)
    · rfl
    · cases b <;> rfl
    · cases b <;> rfl
    · rfl

/-- The indices of the recut of the pair. -/
private theorem pairTerm_column (front : Bool) (σ : Fin 3 → Bool) :
    (pairTerm (P := P) (k := k) front true false).iso.hom.val (bigonState front σ)
        (pairState (P := P) (k := k) front σ) = 1 ∧
      ∀ υ, (pairTerm (P := P) (k := k) front true false).iso.hom.val υ
        (pairState (P := P) (k := k) front σ) ≠ 0 → υ = bigonState front σ := by
  refine ⟨(pairTerm_val (P := P) (k := k) front true false _ _).trans
    (Web.chi_pos ⟨bigon_adm front σ, pairState_labels front σ⟩), fun υ hn => ?_⟩
  by_contra h₀
  refine hn ((pairTerm_val (P := P) (k := k) front true false _ _).trans
    (Web.chi_neg fun h => h₀ ?_))
  have he := (pairState_labels (P := P) (k := k) front σ).symm.trans h.2
  exact funext fun x => (congrFun he (some x)).symm

/-- The resolution of the bigon which gives parallel strands. -/
def bigonIndex (front : Bool) :
    ((pairDisk (P := P) (k := k) front).plug parallelBigon).complex.X.ι :=
  ((pairIndex (P := P) (k := k) true true, pairIndex (P := P) (k := k) false false), ())

private theorem pairRecut_vertex (front : Bool) :
    (pairRecut (P := P) (k := k) front).vertex (bigonIndex front) =
      (braidIndex front true true, braidIndex front false false) := by
  cases front <;> rfl

private theorem pairRecut_block (front : Bool) :
    (pairRecut (P := P) (k := k) front).iso.hom.f (bigonIndex front)
        (braidIndex front true true, braidIndex front false false) =
      (pairTerm (P := P) (k := k) front true false).iso.hom := by
  cases front
  · exact (pairRecut (P := P) (k := k) false).matrix_vertex (bigonIndex false)
  · exact (pairRecut (P := P) (k := k) true).matrix_vertex (bigonIndex true)

private theorem pairRecut_block_ne (front : Bool)
    (t : ((pairDisk (P := P) (k := k) front).plug parallelBigon).complex.X.ι)
    (ht : t ≠ bigonIndex front) : (pairRecut (P := P) (k := k) front).iso.hom.f t
      (braidIndex front true true, braidIndex front false false) = 0 :=
  dite_eq_right fun he => ht ((pairRecut (P := P) (k := k) front).vertex.injective
    (he.trans (pairRecut_vertex front).symm))

/-- The recut of the pair of crossings has a unit column at parallel strands. -/
theorem pairRecut_column (front : Bool) (σ : Fin 3 → Bool) :
    UnitColumn (pairRecut (P := P) (k := k) front).iso.hom (bigonIndex front) (bigonState front σ)
      (braidIndex front true true, braidIndex front false false) (pairState front σ) := by
  exact UnitColumn.of_block (φ := (pairRecut (P := P) (k := k) front).iso.hom)
    (i := bigonIndex front) (j := (braidIndex front true true, braidIndex front false false))
    (pairTerm (P := P) (k := k) front true false).iso.hom (pairRecut_block front)
    (pairRecut_block_ne front) (pairTerm_column front σ)

private theorem bigonEquiv_column (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    UnitColumn (K := (parallelBigon (P := P) (k := k)).complex)
      (L := (r2Strands (P := P) (k := k)).complex) bigonEquiv.hom
      (pairIndex (P := P) (k := k) true true, pairIndex (P := P) (k := k) false false)
      (FoamCat.RII.expandC σ) () σ :=
  projection_column σ hσ

private theorem disk_column (front : Bool) (σ : Fin 3 → Bool)
    (hσ : pairColours front σ false ≠ pairColours front σ true) :
    UnitColumn ((pairDisk (P := P) (k := k) front).map (X := parallelBigon) (Y := r2Strands)
        bigonEquiv.hom) (bigonIndex front) (bigonState front σ) ((), ())
      (Sum.elim (pairColours front σ) (spareColour front σ)) :=
  UnitColumn.disk (P := P) (k := k) front (X := parallelBigon) (Y := r2Strands)
    (bigonEquiv_column (pairColours front σ) hσ) (spareColour front σ) (bigon_adm front σ)

/-- Removing opposite crossings has a unit column at parallel strands, when the two strands have
different colours (F l.1272–1283). -/
theorem positiveNegative_column (front : Bool) (σ : Fin 3 → Bool)
    (hσ : pairColours front σ false ≠ pairColours front σ true) :
    UnitColumn (positiveNegative (P := P) (k := k) front).hom
      (braidIndex front true true, braidIndex front false false) (pairState front σ) () σ := by
  have ha : ((stack (braidCrossing (P := P) (k := k) front true)
      (braidCrossing front false)).complex.X.X
        (braidIndex front true true, braidIndex front false false)).web.Adm (pairState front σ) :=
    Through.adm (σ := σ) (Through.stack (crossing_through (P := P) (k := k) front true σ)
      (crossing_through (P := P) (k := k) front false σ))
  have h₁ := UnitColumn.inv (pairRecut (P := P) (k := k) front).iso (pairRecut_column front σ) ha
  exact (h₁.comp (disk_column front σ hσ)).comp (diskStrands_column front σ)

end ExoticS4.Gl2.Tangle
