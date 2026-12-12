/- Stack associativity and disjoint crossing exchange recuts for MM10 (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Through
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut

/-!
# Stack associativity and disjoint crossing exchange recuts

Every `FoamCat.WebRecut` transports admissible colourings bijectively while
preserving boundary colours, and its matrix evaluates to `+1` on the
transported state. From this we obtain:

1. `stackAssoc`: strict associativity of `Placed.stack` as a `CubeRecut`,
   generated purely by `Equiv.sumAssoc` relabellings.
2. `stackExchangeIso`: chain isomorphism exchanging adjacent `Placed.crossing 0 p`
   and `Placed.crossing 2 q` layers via explicit four-subdivision `WebRecut`
   programs and the Koszul braiding sign `(-1)^{d₀ d₂}`.

Both evaluate to `+1` on `ThroughTest` in both directions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.MM10

open CategoryTheory Equiv
open ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### Colouring transport and matrix entries of `FoamCat.WebRecut` -/

/-- Forward and backward colouring transport along a finite web recut. -/
def webRecutMaps {C : Type} {X Y : FoamCat P k C} :
    FoamCat.WebRecut X Y → ((X.E → Bool) → (Y.E → Bool)) × ((Y.E → Bool) → (X.E → Bool))
  | .identity _ => (id, id)
  | .identify h => (fun σ => h ▸ σ, fun τ => h.symm ▸ τ)
  | @FoamCat.WebRecut.relabel _ _ _ _ _ _ _ _ _ e => (fun σ => σ ∘ e.symm, fun τ => τ ∘ e)
  | .subdivide _ a => (fun σ => Web.extend (σ a) σ, fun τ => τ ∘ some)
  | .offset _ r => (fun σ => (webRecutMaps r).1 σ, fun τ => (webRecutMaps r).2 τ)
  | .reverse r => ((webRecutMaps r).2, (webRecutMaps r).1)
  | .then r s => ((webRecutMaps s).1 ∘ (webRecutMaps r).1,
      (webRecutMaps r).2 ∘ (webRecutMaps s).2)

/-- Forward colouring transport along a finite web recut. -/
abbrev webRecutTransport {C : Type} {X Y : FoamCat P k C} (r : FoamCat.WebRecut X Y) :
    (X.E → Bool) → (Y.E → Bool) := (webRecutMaps r).1

/-- Backward colouring transport along a finite web recut. -/
abbrev webRecutTransportInv {C : Type} {X Y : FoamCat P k C} (r : FoamCat.WebRecut X Y) :
    (Y.E → Bool) → (X.E → Bool) := (webRecutMaps r).2

private theorem subdivide_bdOut {C E : Type} [DecidableEq E]
    (W : Web C E) (a : E) (σ : E → Bool) :
    (W.subdivide a).bdOut (Web.extend (σ a) σ) = W.bdOut σ := by
  funext c
  rfl

private theorem subdivide_bdIn {C E : Type} [DecidableEq E]
    (W : Web C E) (a : E) (σ : E → Bool) :
    (W.subdivide a).bdIn (Web.extend (σ a) σ) = W.bdIn σ := by
  funext c
  simp only [Web.bdIn, Web.subdivide, Web.surgery_out, Web.addCircle_out, Web.surgery_next,
    Web.addCircle_next_some, swap_apply_def]
  split_ifs with h₁ h₂
  · have hca : W.next (W.out c) = a := Option.some_injective _ h₁
    simp [Web.extend, hca]
  · exact h₂.elim
  · rfl

private theorem relabel_bdOut {C E E' : Type} (W : Web C E) (e : E ≃ E') (σ : E → Bool) :
    (W.relabel e).bdOut (σ ∘ e.symm) = W.bdOut σ := by
  funext c
  simp [Web.bdOut, Web.relabel]

private theorem relabel_bdIn {C E E' : Type} (W : Web C E) (e : E ≃ E') (σ : E → Bool) :
    (W.relabel e).bdIn (σ ∘ e.symm) = W.bdIn σ := by
  funext c
  simp [Web.bdIn, Web.relabel]

private theorem webRecut_props {C : Type} {X Y : FoamCat P k C} (r : FoamCat.WebRecut X Y) :
    (∀ σ, X.web.Adm σ → Y.web.Adm (webRecutTransport r σ) ∧
      Y.web.bdOut (webRecutTransport r σ) = X.web.bdOut σ ∧
      Y.web.bdIn (webRecutTransport r σ) = X.web.bdIn σ ∧
      webRecutTransportInv r (webRecutTransport r σ) = σ ∧
      ∀ τ, r.iso.hom.val σ τ = Web.chi (τ = webRecutTransport r σ)) ∧
    (∀ τ, Y.web.Adm τ → X.web.Adm (webRecutTransportInv r τ) ∧
      X.web.bdOut (webRecutTransportInv r τ) = Y.web.bdOut τ ∧
      X.web.bdIn (webRecutTransportInv r τ) = Y.web.bdIn τ ∧
      webRecutTransport r (webRecutTransportInv r τ) = τ ∧
      ∀ σ, r.iso.inv.val τ σ = Web.chi (σ = webRecutTransportInv r τ)) := by
  induction r with
  | identity X =>
    refine ⟨fun σ h => ⟨h, rfl, rfl, rfl, fun τ => ?_⟩,
      fun τ h => ⟨h, rfl, rfl, rfl, fun σ => ?_⟩⟩
    · change X.web.proj σ τ = Web.chi (τ = σ)
      by_cases hst : σ = τ
      · subst τ; simp [Web.proj_apply_self, Web.chi, h]
      · simp [Web.proj_apply_ne _ hst, Web.chi, Ne.symm hst]
    · change X.web.proj τ σ = Web.chi (σ = τ)
      by_cases hst : τ = σ
      · subst σ; simp [Web.proj_apply_self, Web.chi, h]
      · simp [Web.proj_apply_ne _ hst, Web.chi, Ne.symm hst]
  | @identify X Y h =>
    subst h
    refine ⟨fun σ ha => ⟨ha, rfl, rfl, rfl, fun τ => ?_⟩,
      fun τ ha => ⟨ha, rfl, rfl, rfl, fun σ => ?_⟩⟩
    · change X.web.proj σ τ = Web.chi (τ = σ)
      by_cases hst : σ = τ
      · subst τ; simp [Web.proj_apply_self, Web.chi, ha]
      · simp [Web.proj_apply_ne _ hst, Web.chi, Ne.symm hst]
    · change X.web.proj τ σ = Web.chi (σ = τ)
      by_cases hst : τ = σ
      · subst σ; simp [Web.proj_apply_self, Web.chi, ha]
      · simp [Web.proj_apply_ne _ hst, Web.chi, Ne.symm hst]
  | relabel X e =>
    refine ⟨fun σ ha => ⟨(Web.relabel_adm e).mpr (by
        dsimp only [webRecutTransport, webRecutMaps]
        simpa [Function.comp_def] using ha),
      relabel_bdOut X.web e σ, relabel_bdIn X.web e σ,
      by funext x; dsimp only [webRecutTransport, webRecutTransportInv, webRecutMaps]; simp,
      fun τ => ?_⟩, fun τ ha => ?_⟩
    · change Web.chi (X.web.Adm σ ∧ τ ∘ e = σ) = Web.chi (τ = σ ∘ e.symm)
      exact Web.chi_congr ⟨fun h => by funext x; simpa using congrFun h.2 (e.symm x),
        fun h => ⟨ha, by funext x; simp [h]⟩⟩
    · have ha' : X.web.Adm (τ ∘ e) := (Web.relabel_adm e).mp ha
      refine ⟨ha',
        (relabel_bdOut X.web e (τ ∘ e)).symm.trans (by
          have hcomp : (τ ∘ e) ∘ e.symm = τ := by funext x; simp
          rw [hcomp]; rfl),
        (relabel_bdIn X.web e (τ ∘ e)).symm.trans (by
          have hcomp : (τ ∘ e) ∘ e.symm = τ := by funext x; simp
          rw [hcomp]; rfl),
        by funext x; dsimp only [webRecutTransport, webRecutTransportInv, webRecutMaps]; simp,
        fun σ => ?_⟩
      change Web.chi (X.web.Adm σ ∧ τ ∘ e = σ) = Web.chi (σ = τ ∘ e)
      exact Web.chi_congr ⟨fun h => h.2.symm, fun h => ⟨h ▸ ha', h.symm⟩⟩
  | subdivide X a =>
    refine ⟨fun σ ha => ⟨(Web.subdivide_adm X.web a _).mpr ⟨ha, rfl⟩,
      subdivide_bdOut X.web a σ, subdivide_bdIn X.web a σ, rfl, fun τ => ?_⟩, fun τ ha => ?_⟩
    · change Web.chi (X.web.Adm σ ∧ τ = Web.extend (σ a) σ) = Web.chi (τ = Web.extend (σ a) σ)
      exact Web.chi_congr ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
    · obtain ⟨ha', hn⟩ := (Web.subdivide_adm X.web a τ).mp ha
      have heq : Web.extend ((τ ∘ some) a) (τ ∘ some) = τ :=
        ((Web.eq_extend_iff τ (τ (some a)) (τ ∘ some)).mpr ⟨hn, rfl⟩).symm
      refine ⟨ha',
        (subdivide_bdOut X.web a (τ ∘ some)).symm.trans (congrArg (X.web.subdivide a).bdOut heq),
        (subdivide_bdIn X.web a (τ ∘ some)).symm.trans (congrArg (X.web.subdivide a).bdIn heq),
        heq, fun σ => ?_⟩
      change Web.chi (X.web.Adm σ ∧ τ = Web.extend (σ a) σ) = Web.chi (σ = τ ∘ some)
      exact Web.chi_congr ⟨fun h => ((Web.eq_extend_iff τ (σ a) σ).mp h.2).2.symm,
        fun h => ⟨h ▸ ha', by subst σ; exact heq.symm⟩⟩
  | offset n r ih => exact ih
  | reverse r ih => exact ⟨ih.2, ih.1⟩
  | «then» r s ihr ihs =>
    refine ⟨fun σ ha => ?_, fun τ ha => ?_⟩
    · obtain ⟨hy, hout₁, hin₁, hinv₁, hval₁⟩ := ihr.1 σ ha
      obtain ⟨hz, hout₂, hin₂, hinv₂, hval₂⟩ := ihs.1 (webRecutTransport r σ) hy
      refine ⟨hz, hout₂.trans hout₁, hin₂.trans hin₁,
        (congrArg (webRecutTransportInv r) hinv₂).trans hinv₁, fun τ => ?_⟩
      change (r.iso.hom.val ⬝ s.iso.hom.val) σ τ = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (webRecutTransport r σ)]
      · rw [hval₁, Web.chi_pos rfl, one_mul, hval₂]; rfl
      · intro υ _ hυ
        rw [hval₁, Web.chi_neg hυ, zero_mul]
      · simp
    · obtain ⟨hy, hout₂, hin₂, hinv₂, hval₂⟩ := ihs.2 τ ha
      obtain ⟨hx, hout₁, hin₁, hinv₁, hval₁⟩ := ihr.2 (webRecutTransportInv s τ) hy
      refine ⟨hx, hout₁.trans hout₂, hin₁.trans hin₂,
        (congrArg (webRecutTransport s) hinv₁).trans hinv₂, fun σ => ?_⟩
      change (s.iso.inv.val ⬝ r.iso.inv.val) τ σ = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (webRecutTransportInv s τ)]
      · rw [hval₂, Web.chi_pos rfl, one_mul, hval₁]; rfl
      · intro υ _ hυ
        rw [hval₂, Web.chi_neg hυ, zero_mul]
      · simp

theorem webRecutTransport_adm {C : Type} {X Y : FoamCat P k C} (r : FoamCat.WebRecut X Y)
    {σ : X.E → Bool} (h : X.web.Adm σ) : Y.web.Adm (webRecutTransport r σ) :=
  (webRecut_props r).1 σ h |>.1

theorem webRecutTransportInv_adm {C : Type} {X Y : FoamCat P k C} (r : FoamCat.WebRecut X Y)
    {τ : Y.E → Bool} (h : Y.web.Adm τ) : X.web.Adm (webRecutTransportInv r τ) :=
  (webRecut_props r).2 τ h |>.1

theorem webRecutTransport_cutColors {X Y : FoamCat P k (Fin 4)} (r : FoamCat.WebRecut X Y)
    (top : Bool) {σ : X.E → Bool} (h : X.web.Adm σ) :
    cutColors top Y.web (webRecutTransport r σ) = cutColors top X.web σ := by
  have hp := (webRecut_props r).1 σ h
  funext c
  unfold cutColors
  split_ifs
  · exact congrFun hp.2.1 c
  · exact congrFun hp.2.2.1 c

theorem webRecutTransportInv_cutColors {X Y : FoamCat P k (Fin 4)} (r : FoamCat.WebRecut X Y)
    (top : Bool) {τ : Y.E → Bool} (h : Y.web.Adm τ) :
    cutColors top X.web (webRecutTransportInv r τ) = cutColors top Y.web τ := by
  have hp := (webRecut_props r).2 τ h
  funext c
  unfold cutColors
  split_ifs
  · exact congrFun hp.2.1 c
  · exact congrFun hp.2.2.1 c

theorem webRecut_iso_hom_val {C : Type} {X Y : FoamCat P k C} (r : FoamCat.WebRecut X Y)
    {σ : X.E → Bool} (h : X.web.Adm σ) (τ : Y.E → Bool) :
    r.iso.hom.val σ τ = Web.chi (τ = webRecutTransport r σ) :=
  (webRecut_props r).1 σ h |>.2.2.2.2 τ

theorem webRecut_iso_inv_val {C : Type} {X Y : FoamCat P k C} (r : FoamCat.WebRecut X Y)
    {τ : Y.E → Bool} (h : Y.web.Adm τ) (σ : X.E → Bool) :
    r.iso.inv.val τ σ = Web.chi (σ = webRecutTransportInv r τ) :=
  (webRecut_props r).2 τ h |>.2.2.2.2 σ

/-- General saddle commutation criterion for two finite `WebRecut`s. -/
theorem webRecut_comm_saddle {C E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {W₁ W₂ : Web C E} {V₁ V₂ : Web C F} {n₁ n₂ m₁ m₂ : ℤ}
    (r₁ : FoamCat.WebRecut (⟨E, W₁, n₁⟩ : FoamCat P k C) ⟨F, V₁, m₁⟩)
    (r₂ : FoamCat.WebRecut (⟨E, W₂, n₂⟩ : FoamCat P k C) ⟨F, V₂, m₂⟩)
    (f : (⟨E, W₁, n₁⟩ : FoamCat P k C) ⟶ ⟨E, W₂, n₂⟩)
    (g : (⟨F, V₁, m₁⟩ : FoamCat P k C) ⟶ ⟨F, V₂, m₂⟩)
    (a₁ b₁ : E) (a₂ b₂ : F)
    (hf : f.val = W₁.saddleMat P a₁ b₁)
    (hg : g.val = V₁.saddleMat P a₂ b₂)
    (hAdm2 : ∀ σ, W₁.Adm σ → σ a₁ = σ b₁ → W₂.Adm σ)
    (hcol : ∀ σ, W₁.Adm σ →
      webRecutTransport r₁ σ a₂ = σ a₁ ∧ webRecutTransport r₁ σ b₂ = σ b₁)
    (htr : ∀ σ, W₁.Adm σ → σ a₁ = σ b₁ →
      webRecutTransport r₂ σ = webRecutTransport r₁ σ) :
    f ≫ r₂.iso.hom = r₁.iso.hom ≫ g := by
  apply FoamCat.hom_ext
  ext σ τ
  rw [FoamCat.comp_val, FoamCat.comp_val, hf, hg, Web.saddleMat, Web.saddleMat,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hA : W₁.Adm σ
  · rw [webRecut_iso_hom_val r₁ hA]
    obtain ⟨ha₂, hb₂⟩ := hcol σ hA
    by_cases hEq : σ a₁ = σ b₁
    · rw [webRecut_iso_hom_val r₂ (hAdm2 σ hA hEq), htr σ hA hEq]
      by_cases hτ : τ = webRecutTransport r₁ σ
      · subst τ
        have hY : V₁.Adm (webRecutTransport r₁ σ) := webRecutTransport_adm r₁ hA
        simp [Web.chi, hA, hEq, hY, ha₂, hb₂]
      · simp [Web.chi, hτ]
    · by_cases hτ : τ = webRecutTransport r₁ σ
      · subst τ
        simp [Web.chi, hEq, ha₂, hb₂]
      · simp [Web.chi, hEq, hτ]
  · have hzero : r₁.iso.hom.val σ τ = 0 := by
      by_contra hne
      exact hA (r₁.iso.hom.property.supported _ _ hne).1
    simp [Web.chi, hA, hzero]

/-! ### `ThroughTest` helpers for recuts and stacked contexts -/

/-- Pull back a `ThroughTest` along a vertex bijection with termwise `WebRecut`s. -/
def ThroughTest.ofWebRecutEquiv {D E : Diagram P k (Fin 4)} (v : ThroughTest E)
    (e : D.complex.X.ι ≃ E.complex.X.ι)
    (r : ∀ i, FoamCat.WebRecut (D.complex.X.X i) (E.complex.X.X (e i))) :
    ThroughTest D where
  index := e.symm v.index
  color i := webRecutTransportInv (r i) (v.color (e i))
  only := by
    intro i σ ha ht
    have hta := webRecutTransport_adm (r i) ha
    have htt : cutColors true (E.complex.X.X (e i)).web (webRecutTransport (r i) σ) =
        alternating := (webRecutTransport_cutColors (r i) true ha).trans ht
    obtain ⟨he, hcol, hbot⟩ := v.only (e i) _ hta htt
    have hi : i = e.symm v.index := (e.eq_symm_apply).mpr he
    have hσ : σ = webRecutTransportInv (r i) (v.color (e i)) := by
      rw [← hcol]
      exact ((webRecut_props (r i)).1 σ ha).2.2.2.1.symm
    exact ⟨hi, hσ, (webRecutTransport_cutColors (r i) false ha).symm.trans hbot⟩
  realized := by
    have hreal : ∀ j, j = v.index → (E.complex.X.X j).web.Adm (v.color j) ∧
        cutColors true (E.complex.X.X j).web (v.color j) = alternating := by
      rintro _ rfl; exact v.realized
    obtain ⟨hadm, htop⟩ := hreal (e (e.symm v.index)) (e.apply_symm_apply v.index)
    exact ⟨webRecutTransportInv_adm (r (e.symm v.index)) hadm,
      (webRecutTransportInv_cutColors (r (e.symm v.index)) true hadm).trans htop⟩

/-- Any matrix whose tested block is a `WebRecut` forward cylinder evaluates to `+1`. -/
theorem ThroughTest.entry_of_webRecut {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (f : D.complex.X ⟶ E.complex.X)
    (r : FoamCat.WebRecut (D.complex.X.X u.index) (E.complex.X.X v.index))
    (h : f u.index v.index = r.iso.hom) : u.entry v f = 1 := by
  unfold ThroughTest.entry
  rw [h, webRecut_iso_hom_val r u.realized.1]
  have hta := webRecutTransport_adm r u.realized.1
  have htt := (webRecutTransport_cutColors r true u.realized.1).trans u.realized.2
  have heq := (v.only v.index _ hta htt).2.1
  exact Web.chi_pos heq.symm

/-- Any matrix whose tested block is a `WebRecut` inverse cylinder evaluates to `+1`. -/
theorem ThroughTest.entry_of_webRecut_inv {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (f : D.complex.X ⟶ E.complex.X)
    (r : FoamCat.WebRecut (E.complex.X.X v.index) (D.complex.X.X u.index))
    (h : f u.index v.index = r.iso.inv) : u.entry v f = 1 :=
  u.entry_of_webRecut v f r.reverse h

/-- Negate an isomorphism according to a Koszul exponent `s`. -/
def signedIso {A : Type*} [Category A] [Preadditive A] {X Y : A} (s : ℤ) (e : X ≅ Y) : X ≅ Y where
  hom := s.negOnePow • e.hom
  inv := s.negOnePow • e.inv
  hom_inv_id := by
    rw [Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _)]
    simp
  inv_hom_id := by
    rw [Units.smul_def, Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _)]
    simp

@[simp] theorem signedIso_zero {A : Type*} [Category A] [Preadditive A] {X Y : A} (e : X ≅ Y) :
    signedIso 0 e = e := by
  ext; simp [signedIso]

/-- A coordinate isomorphism whose tested block is a `WebRecut` with trivial sign evaluates
to `+1` in both directions. -/
theorem ThroughTest.entry_coordinateIso {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E)
    (e : D.complex.X.ι ≃ E.complex.X.ι)
    (c : ∀ i, D.complex.X.X i ≅ E.complex.X.X (e i))
    (hd : ∀ i, E.complex.deg (e i) = D.complex.deg i)
    (hc : ∀ i j, D.complex.d i j ≫ (c j).hom = (c i).hom ≫ E.complex.d (e i) (e j))
    (hv : e u.index = v.index)
    (r : FoamCat.WebRecut (D.complex.X.X u.index) (E.complex.X.X v.index))
    (hr : (c u.index).hom ≫ eqToHom (congrArg E.complex.X.X hv) = r.iso.hom) :
    let Φ := Cx.coordinateIso D.complex E.complex e c hd hc
    u.entry v Φ.hom.f = 1 ∧ v.entry u Φ.inv.f = 1 := by
  intro Φ
  have hf : u.entry v Φ.hom.f = 1 := by
    refine u.entry_of_webRecut v Φ.hom.f r ?_
    change MatIndex.coordinateHom e c u.index v.index = r.iso.hom
    simp only [MatIndex.coordinateHom, dite_eq_left hv, hr]
  have hb : v.entry u Φ.inv.f = 1 := by
    have hprod := (u.entry_equiv v (Cx.HEquiv.ofIso Φ)).1
    change u.entry v Φ.hom.f * v.entry u Φ.inv.f = 1 at hprod
    rwa [hf, one_mul] at hprod
  exact ⟨hf, hb⟩

/-- One-hole context placing a diagram below a fixed upper diagram. -/
def stackLeftContext (L : Diagram P k (Fin 4)) : DiagramContext P k (Fin 4) (Fin 4) :=
  .close Placed.stackingBoundary (.reglue (Equiv.sumComm _ _) (.right L .hole))

/-- One-hole context placing a diagram above a fixed lower diagram. -/
def stackRightContext (L : Diagram P k (Fin 4)) : DiagramContext P k (Fin 4) (Fin 4) :=
  .close Placed.stackingBoundary (.reglue (Equiv.sumComm _ _) (.left .hole L))

theorem ThroughTest.entry_stackLeft {L D E : Diagram P k (Fin 4)}
    (uL : ThroughTest L) (uD : ThroughTest D) (uE : ThroughTest E)
    (φ : D.complex ⟶ E.complex) :
    (uL.stack uD).entry (uL.stack uE) ((stackLeftContext L).map φ).f =
      uD.entry uE φ.f := by
  have h1 : (stackWeb (L.complex.X.X uL.index).web (D.complex.X.X uD.index).web).Adm
      (Sum.elim (uL.color uL.index) (uD.color uD.index)) := (uL.stack uD).realized.1
  change ((stackWeb (L.complex.X.X uL.index).web (D.complex.X.X uD.index).web).proj ⬝
    Web.tmul ((𝟙 L.complex.X) uL.index uL.index).val (φ.f uD.index uE.index).val)
    (Sum.elim (uL.color uL.index) (uD.color uD.index))
    (Sum.elim (uL.color uL.index) (uE.color uE.index)) = _
  rw [Mat_.id_apply_self, FoamCat.id_val]
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.diagonal_apply, ite_true,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [Web.chi_pos h1, Web.chi_pos uL.realized.1, one_mul, one_mul]
  rfl

theorem ThroughTest.entry_stackRight {D E L : Diagram P k (Fin 4)}
    (uD : ThroughTest D) (uE : ThroughTest E) (uL : ThroughTest L)
    (φ : D.complex ⟶ E.complex) :
    (uD.stack uL).entry (uE.stack uL) ((stackRightContext L).map φ).f =
      uD.entry uE φ.f := by
  have h1 : (stackWeb (D.complex.X.X uD.index).web (L.complex.X.X uL.index).web).Adm
      (Sum.elim (uD.color uD.index) (uL.color uL.index)) := (uD.stack uL).realized.1
  change ((stackWeb (D.complex.X.X uD.index).web (L.complex.X.X uL.index).web).proj ⬝
    Web.tmul (φ.f uD.index uE.index).val ((𝟙 L.complex.X) uL.index uL.index).val)
    (Sum.elim (uD.color uD.index) (uL.color uL.index))
    (Sum.elim (uE.color uE.index) (uL.color uL.index)) = _
  rw [Mat_.id_apply_self, FoamCat.id_val]
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.diagonal_apply, ite_true,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [Web.chi_pos h1, Web.chi_pos uL.realized.1, one_mul, mul_one]
  rfl

/-! ### Building Block 1: Associativity of `Placed.stack` -/

private theorem stackWeb_next_inl_out {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    (c : Fin 4) : (stackWeb U V).next (.inl (U.out c)) = .inr (V.next (V.out c)) :=
  Web.reglue_next_out (U.tensor V) (Equiv.sumComm _ _) (.inl c)

private theorem stackWeb_next_inr_out {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    (c : Fin 4) : (stackWeb U V).next (.inr (V.out c)) = .inl (U.next (U.out c)) :=
  Web.reglue_next_out (U.tensor V) (Equiv.sumComm _ _) (.inr c)

private theorem stackWeb_next_inl_int {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    {p : E} (hp : p ∉ Set.range U.out) : (stackWeb U V).next (.inl p) = .inl (U.next p) :=
  Web.reglue_next_of_notMem (U.tensor V) (Equiv.sumComm _ _) (by
    rintro ⟨c | c, hc⟩
    · exact hp ⟨c, Sum.inl_injective hc⟩
    · exact Sum.inr_ne_inl hc)

private theorem stackWeb_next_inr_int {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    {p : F} (hp : p ∉ Set.range V.out) : (stackWeb U V).next (.inr p) = .inr (V.next p) :=
  Web.reglue_next_of_notMem (U.tensor V) (Equiv.sumComm _ _) (by
    rintro ⟨c | c, hc⟩
    · exact Sum.inl_ne_inr hc
    · exact hp ⟨c, Sum.inr_injective hc⟩)

private theorem notMem_stackWeb_inl {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    {p : E} (h : ∀ c : Fin 4, c.val % 2 = 0 → U.out c ≠ p) :
    Sum.inl p ∉ Set.range (stackWeb U V).out := by
  rintro ⟨d, hd⟩
  by_cases hde : d.val % 2 = 0
  · simp only [stackWeb, Web.reindex_out, Web.reglue_out, Placed.stackingBoundary,
      Function.Embedding.coeFn_mk, ite_eq_left hde, Web.tensor_out_inl] at hd
    exact h d hde (Sum.inl_injective hd)
  · simp only [stackWeb, Web.reindex_out, Web.reglue_out, Placed.stackingBoundary,
      Function.Embedding.coeFn_mk, ite_eq_right hde, Web.tensor_out_inr] at hd
    exact Sum.inr_ne_inl hd

private theorem notMem_stackWeb_inr {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    {p : F} (h : ∀ c : Fin 4, c.val % 2 ≠ 0 → V.out c ≠ p) :
    Sum.inr p ∉ Set.range (stackWeb U V).out := by
  rintro ⟨d, hd⟩
  by_cases hde : d.val % 2 = 0
  · simp only [stackWeb, Web.reindex_out, Web.reglue_out, Placed.stackingBoundary,
      Function.Embedding.coeFn_mk, ite_eq_left hde, Web.tensor_out_inl] at hd
    exact Sum.inl_ne_inr hd
  · simp only [stackWeb, Web.reindex_out, Web.reglue_out, Placed.stackingBoundary,
      Function.Embedding.coeFn_mk, ite_eq_right hde, Web.tensor_out_inr] at hd
    exact h d hde (Sum.inr_injective hd)

/-- Vertical stacking of four-strand webs is strictly associative up to `Equiv.sumAssoc`. -/
theorem stackWeb_assoc {E₁ E₂ E₃ : Type} (U : Web (Fin 4) E₁) (V : Web (Fin 4) E₂)
    (W : Web (Fin 4) E₃) :
    (stackWeb (stackWeb U V) W).relabel (Equiv.sumAssoc E₁ E₂ E₃) =
      stackWeb U (stackWeb V W) := by
  apply Web.ext
  · apply Equiv.ext
    rintro (p | (p | p))
    · by_cases hp : p ∈ Set.range U.out
      · obtain ⟨c, rfl⟩ := hp
        by_cases hc : c.val % 2 = 0
        · have ho : (stackWeb U V).out c = .inl (U.out c) := by
            simp [stackWeb, Placed.stackingBoundary, hc]
          have ho' : (stackWeb V W).out c = .inl (V.out c) := by
            simp [stackWeb, Placed.stackingBoundary, hc]
          change Equiv.sumAssoc E₁ E₂ E₃
              ((stackWeb (stackWeb U V) W).next (.inl (.inl (U.out c)))) =
            (stackWeb U (stackWeb V W)).next (.inl (U.out c))
          rw [← ho, stackWeb_next_inl_out, stackWeb_next_inl_out, ho', stackWeb_next_inl_out]
          rfl
        · have hnot : Sum.inl (U.out c) ∉ Set.range (stackWeb U V).out :=
            notMem_stackWeb_inl U V fun d hde he => hc (U.out.injective he ▸ hde)
          have hvw : (stackWeb V W).out c = .inr (W.out c) := by
            simp [stackWeb, Placed.stackingBoundary, hc]
          change Equiv.sumAssoc E₁ E₂ E₃
              ((stackWeb (stackWeb U V) W).next (.inl (.inl (U.out c)))) =
            (stackWeb U (stackWeb V W)).next (.inl (U.out c))
          rw [stackWeb_next_inl_int _ _ hnot, stackWeb_next_inl_out, stackWeb_next_inl_out,
            hvw, stackWeb_next_inr_out]
          rfl
      · have hnot : Sum.inl p ∉ Set.range (stackWeb U V).out :=
          notMem_stackWeb_inl U V fun d _ he => hp ⟨d, he⟩
        change Equiv.sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inl (.inl p))) =
          (stackWeb U (stackWeb V W)).next (.inl p)
        rw [stackWeb_next_inl_int _ _ hnot, stackWeb_next_inl_int _ _ hp,
          stackWeb_next_inl_int _ _ hp]
        rfl
    · by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        by_cases hc : c.val % 2 = 0
        · have hnot : Sum.inr (V.out c) ∉ Set.range (stackWeb U V).out :=
            notMem_stackWeb_inr U V fun d hde he => hde (V.out.injective he ▸ hc)
          have ho' : (stackWeb V W).out c = .inl (V.out c) := by
            simp [stackWeb, Placed.stackingBoundary, hc]
          change Equiv.sumAssoc E₁ E₂ E₃
              ((stackWeb (stackWeb U V) W).next (.inl (.inr (V.out c)))) =
            (stackWeb U (stackWeb V W)).next (.inr (.inl (V.out c)))
          rw [stackWeb_next_inl_int _ _ hnot, stackWeb_next_inr_out, ← ho', stackWeb_next_inr_out]
          rfl
        · have ho : (stackWeb U V).out c = .inr (V.out c) := by
            simp [stackWeb, Placed.stackingBoundary, hc]
          have hnot' : Sum.inl (V.out c) ∉ Set.range (stackWeb V W).out :=
            notMem_stackWeb_inl V W fun d hde he => hc (V.out.injective he ▸ hde)
          change Equiv.sumAssoc E₁ E₂ E₃
              ((stackWeb (stackWeb U V) W).next (.inl (.inr (V.out c)))) =
            (stackWeb U (stackWeb V W)).next (.inr (.inl (V.out c)))
          rw [← ho, stackWeb_next_inl_out, stackWeb_next_inr_int _ _ hnot', stackWeb_next_inl_out]
          rfl
      · have hnot : Sum.inr p ∉ Set.range (stackWeb U V).out :=
          notMem_stackWeb_inr U V fun d _ he => hp ⟨d, he⟩
        have hnot' : Sum.inl p ∉ Set.range (stackWeb V W).out :=
          notMem_stackWeb_inl V W fun d _ he => hp ⟨d, he⟩
        change Equiv.sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inl (.inr p))) =
          (stackWeb U (stackWeb V W)).next (.inr (.inl p))
        rw [stackWeb_next_inl_int _ _ hnot, stackWeb_next_inr_int _ _ hp,
          stackWeb_next_inr_int _ _ hnot', stackWeb_next_inl_int _ _ hp]
        rfl
    · by_cases hp : p ∈ Set.range W.out
      · obtain ⟨c, rfl⟩ := hp
        by_cases hc : c.val % 2 = 0
        · have ho : (stackWeb U V).out c = .inl (U.out c) := by
            simp [stackWeb, Placed.stackingBoundary, hc]
          have hnot' : Sum.inr (W.out c) ∉ Set.range (stackWeb V W).out :=
            notMem_stackWeb_inr V W fun d hde he => hde (W.out.injective he ▸ hc)
          change Equiv.sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inr (W.out c))) =
            (stackWeb U (stackWeb V W)).next (.inr (.inr (W.out c)))
          rw [stackWeb_next_inr_out, ho, stackWeb_next_inl_out,
            stackWeb_next_inr_int _ _ hnot', stackWeb_next_inr_out]
          rfl
        · have ho : (stackWeb U V).out c = .inr (V.out c) := by
            simp [stackWeb, Placed.stackingBoundary, hc]
          have ho' : (stackWeb V W).out c = .inr (W.out c) := by
            simp [stackWeb, Placed.stackingBoundary, hc]
          change Equiv.sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inr (W.out c))) =
            (stackWeb U (stackWeb V W)).next (.inr (.inr (W.out c)))
          rw [stackWeb_next_inr_out, ho, stackWeb_next_inr_out, ← ho', stackWeb_next_inr_out]
          rfl
      · have hnot' : Sum.inr p ∉ Set.range (stackWeb V W).out :=
          notMem_stackWeb_inr V W fun d _ he => hp ⟨d, he⟩
        change Equiv.sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inr p)) =
          (stackWeb U (stackWeb V W)).next (.inr (.inr p))
        rw [stackWeb_next_inr_int _ _ hp, stackWeb_next_inr_int _ _ hnot',
          stackWeb_next_inr_int _ _ hp]
        rfl
  · apply Function.Embedding.ext
    intro c
    fin_cases c <;> rfl

/-- Object-level vertical stacking in `FoamCat P k (Fin 4)`. -/
abbrev stackObj (X Y : FoamCat P k (Fin 4)) : FoamCat P k (Fin 4) :=
  (FoamCat.reindex Placed.stackingBoundary).obj
    ((FoamCat.reglue (Equiv.sumComm _ _)).obj (FoamCat.tensor.obj X Y))

/-- Morphism-level vertical stacking in `FoamCat P k (Fin 4)`. -/
def stackHom {X X' Y Y' : FoamCat P k (Fin 4)} (f : X ⟶ X') (g : Y ⟶ Y') :
    stackObj X Y ⟶ stackObj X' Y' :=
  (FoamCat.reindex Placed.stackingBoundary).map
    ((FoamCat.reglue (Equiv.sumComm _ _)).map (FoamCat.tensor.map f g))

/-- Stacking of foam objects is associative up to `Equiv.sumAssoc`. -/
theorem stackObj_assoc (X Y Z : FoamCat P k (Fin 4)) :
    (stackObj (stackObj X Y) Z).relabel (Equiv.sumAssoc X.E Y.E Z.E) =
      stackObj X (stackObj Y Z) := by
  dsimp [FoamCat.relabel, stackObj, FoamCat.reindex, FoamCat.reglue, FoamCat.tensor,
    FoamCat.tensorObj]
  congr 1
  · exact stackWeb_assoc X.web Y.web Z.web
  · exact add_assoc X.shift Y.shift Z.shift

/-- Finite relabelling recut realizing associativity on objects. -/
def stackAssocRecut (X Y Z : FoamCat P k (Fin 4)) :
    FoamCat.WebRecut (stackObj (stackObj X Y) Z) (stackObj X (stackObj Y Z)) :=
  (FoamCat.WebRecut.relabel (stackObj (stackObj X Y) Z) (Equiv.sumAssoc X.E Y.E Z.E)).then
    (.identify (stackObj_assoc X Y Z))

private theorem stackWeb_adm_left {E F : Type} {U : Web (Fin 4) E} {V : Web (Fin 4) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb U V).Adm σ) : U.Adm (σ ∘ Sum.inl) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).1

private theorem stackWeb_adm_right {E F : Type} {U : Web (Fin 4) E} {V : Web (Fin 4) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb U V).Adm σ) : V.Adm (σ ∘ Sum.inr) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).2

private theorem comp_eqToHom_sameE {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W₁ W₂ : Web C E} {n₁ n₂ : ℤ}
    (f : X ⟶ (⟨E, W₁, n₁⟩ : FoamCat P k C)) (hw : W₁ = W₂) (hn : n₁ = n₂)
    (h : (⟨E, W₁, n₁⟩ : FoamCat P k C) = ⟨E, W₂, n₂⟩) :
    (f ≫ eqToHom h).val = f.val := by
  subst hw; subst hn
  rw [eqToHom_refl, Category.comp_id]

private theorem stackAssocRecut_val (X Y Z : FoamCat P k (Fin 4)) :
    (stackAssocRecut (P := P) (k := k) X Y Z).iso.hom.val =
      (stackWeb (stackWeb X.web Y.web) Z.web).relabelMat (Equiv.sumAssoc X.E Y.E Z.E) :=
  comp_eqToHom_sameE
    ((stackObj (stackObj X Y) Z).relabelIso (Equiv.sumAssoc X.E Y.E Z.E)).hom
    (stackWeb_assoc X.web Y.web Z.web) (add_assoc X.shift Y.shift Z.shift)
    (stackObj_assoc X Y Z)

private theorem stackAssocRecut_natural {X X' Y Y' Z Z' : FoamCat P k (Fin 4)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    stackHom (stackHom f g) h ≫ (stackAssocRecut X' Y' Z').iso.hom =
      (stackAssocRecut X Y Z).iso.hom ≫ stackHom f (stackHom g h) := by
  apply FoamCat.hom_ext
  ext σ τ
  rw [FoamCat.comp_val, FoamCat.comp_val, stackAssocRecut_val, stackAssocRecut_val]
  change ((stackHom (stackHom f g) h).val ⬝
    (stackWeb (stackWeb X'.web Y'.web) Z'.web).relabelMat (Equiv.sumAssoc X'.E Y'.E Z'.E)) σ τ =
    ((stackWeb (stackWeb X.web Y.web) Z.web).relabelMat (Equiv.sumAssoc X.E Y.E Z.E) ⬝
      (stackHom f (stackHom g h)).val) σ τ
  rw [Web.mul_relabelMat_apply]
  have hmul : ((stackWeb (stackWeb X.web Y.web) Z.web).relabelMat (Equiv.sumAssoc X.E Y.E Z.E) ⬝
      (stackHom f (stackHom g h)).val) σ τ =
      Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm σ) *
        (stackHom f (stackHom g h)).val (σ ∘ (Equiv.sumAssoc X.E Y.E Z.E).symm) τ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ (Equiv.sumAssoc X.E Y.E Z.E).symm)]
    · simp only [Web.relabelMat, Function.comp_def, Equiv.symm_apply_apply, and_true]
      rfl
    · intro b _ hb
      have hne : b ∘ Equiv.sumAssoc X.E Y.E Z.E ≠ σ := fun he =>
        hb (by funext x; simpa using congrFun he ((Equiv.sumAssoc X.E Y.E Z.E).symm x))
      simp [Web.relabelMat, Web.chi, hne]
    · simp
  rw [hmul]
  by_cases hL : (stackWeb (stackWeb X.web Y.web) Z.web).Adm σ
  · have hR : (stackWeb X.web (stackWeb Y.web Z.web)).Adm
        (σ ∘ (Equiv.sumAssoc X.E Y.E Z.E).symm) := by
      rw [← stackWeb_assoc, Web.relabel_adm]
      simpa [Function.comp_def] using hL
    have hUV : (stackWeb X.web Y.web).Adm (σ ∘ Sum.inl) := stackWeb_adm_left hL
    have hVW : (stackWeb Y.web Z.web).Adm
        ((σ ∘ (Equiv.sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inr) := stackWeb_adm_right hR
    have hvalL : (stackHom (stackHom f g) h).val σ (τ ∘ Equiv.sumAssoc X'.E Y'.E Z'.E) =
        f.val (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl) *
        g.val (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inl) *
        h.val (σ ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr) := by
      change ((stackWeb (stackWeb X.web Y.web) Z.web).proj ⬝
        Web.tmul ((stackWeb X.web Y.web).proj ⬝ Web.tmul f.val g.val) h.val) σ
          (τ ∘ Equiv.sumAssoc X'.E Y'.E Z'.E) = _
      simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Web.chi_pos hL, Web.chi_pos hUV,
        one_mul]
      rfl
    have hvalR : (stackHom f (stackHom g h)).val (σ ∘ (Equiv.sumAssoc X.E Y.E Z.E).symm) τ =
        f.val (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl) *
        g.val (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inl) *
        h.val (σ ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr) := by
      change ((stackWeb X.web (stackWeb Y.web Z.web)).proj ⬝
        Web.tmul f.val ((stackWeb Y.web Z.web).proj ⬝ Web.tmul g.val h.val))
          (σ ∘ (Equiv.sumAssoc X.E Y.E Z.E).symm) τ = _
      simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Web.chi_pos hR, Web.chi_pos hVW,
        one_mul]
      rw [mul_assoc]
      rfl
    by_cases hT : (stackWeb (stackWeb X'.web Y'.web) Z'.web).Adm
        (τ ∘ Equiv.sumAssoc X'.E Y'.E Z'.E)
    · erw [hvalL, hvalR, Web.chi_pos hT, Web.chi_pos hL, mul_one, one_mul]
    · have hzero : (stackHom (stackHom f g) h).val σ (τ ∘ Equiv.sumAssoc X'.E Y'.E Z'.E) = 0 := by
        by_contra hne
        exact hT ((stackHom (stackHom f g) h).property.supported _ _ hne).2.1
      rw [hvalL] at hzero
      erw [hvalL, hvalR, hzero, zero_mul, mul_zero]
  · have hzeroL : (stackHom (stackHom f g) h).val σ (τ ∘ Equiv.sumAssoc X'.E Y'.E Z'.E) = 0 := by
      by_contra hne
      exact hL ((stackHom (stackHom f g) h).property.supported _ _ hne).1
    erw [hzeroL, zero_mul, Web.chi_neg hL, zero_mul]

private theorem stackHom_add_left {X X' Y Y' : FoamCat P k (Fin 4)}
    (f₁ f₂ : X ⟶ X') (g : Y ⟶ Y') :
    stackHom (f₁ + f₂) g = stackHom f₁ g + stackHom f₂ g := by
  simp only [stackHom, Pairing.map_add_left, Functor.map_add]

private theorem stackHom_add_right {X X' Y Y' : FoamCat P k (Fin 4)}
    (f : X ⟶ X') (g₁ g₂ : Y ⟶ Y') :
    stackHom f (g₁ + g₂) = stackHom f g₁ + stackHom f g₂ := by
  simp only [stackHom, Pairing.map_add_right, Functor.map_add]

private theorem stackHom_zsmul_left {X X' Y Y' : FoamCat P k (Fin 4)}
    (n : ℤ) (f : X ⟶ X') (g : Y ⟶ Y') :
    stackHom (n • f) g = n • stackHom f g := by
  apply FoamCat.hom_ext
  change (stackWeb X.web Y.web).proj ⬝ Web.tmul (n • f.val) g.val =
    n • ((stackWeb X.web Y.web).proj ⬝ Web.tmul f.val g.val)
  ext σ τ
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.smul_apply, zsmul_eq_mul]
  ring

private theorem stackHom_zsmul_right {X X' Y Y' : FoamCat P k (Fin 4)}
    (n : ℤ) (f : X ⟶ X') (g : Y ⟶ Y') :
    stackHom f (n • g) = n • stackHom f g := by
  apply FoamCat.hom_ext
  change (stackWeb X.web Y.web).proj ⬝ Web.tmul f.val (n • g.val) =
    n • ((stackWeb X.web Y.web).proj ⬝ Web.tmul f.val g.val)
  ext σ τ
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.smul_apply, zsmul_eq_mul]
  ring

private theorem stack_d_eq {U V : Diagram P k (Fin 4)}
    (i₁ i₂ : U.complex.X.ι) (j₁ j₂ : V.complex.X.ι) :
    (Placed.stack U V).complex.d (i₁, j₁) (i₂, j₂) =
      stackHom (U.complex.d i₁ i₂) ((𝟙 V.complex.X) j₁ j₂) +
        stackHom (U.complex.sgn i₁ i₂) (V.complex.d j₁ j₂) := by
  change (FoamCat.reindex Placed.stackingBoundary).map
    ((FoamCat.reglue (Equiv.sumComm _ _)).map
      (FoamCat.tensor.map (U.complex.d i₁ i₂) ((𝟙 V.complex.X) j₁ j₂) +
        FoamCat.tensor.map (U.complex.sgn i₁ i₂) (V.complex.d j₁ j₂))) = _
  simp only [Functor.map_add, stackHom]

theorem stackAssoc_edge {A B C : Diagram P k (Fin 4)}
    (i₁ i₂ : A.complex.X.ι) (j₁ j₂ : B.complex.X.ι) (l₁ l₂ : C.complex.X.ι) :
    (Placed.stack (Placed.stack A B) C).complex.d ((i₁, j₁), l₁) ((i₂, j₂), l₂) ≫
      (stackAssocRecut (A.complex.X.X i₂) (B.complex.X.X j₂) (C.complex.X.X l₂)).iso.hom =
    (stackAssocRecut (A.complex.X.X i₁) (B.complex.X.X j₁) (C.complex.X.X l₁)).iso.hom ≫
      (Placed.stack A (Placed.stack B C)).complex.d (i₁, (j₁, l₁)) (i₂, (j₂, l₂)) := by
  have hBCid : ((𝟙 (Placed.stack B C).complex.X) (j₁, l₁) (j₂, l₂)) =
      stackHom ((𝟙 B.complex.X) j₁ j₂) ((𝟙 C.complex.X) l₁ l₂) := by
    by_cases hj : j₁ = j₂
    · subst j₂
      by_cases hl : l₁ = l₂
      · subst l₂
        simp only [Mat_.id_apply_self, stackHom, Pairing.map_id]
        exact ((FoamCat.reindex Placed.stackingBoundary).map_id _).symm.trans
          (congrArg (FoamCat.reindex Placed.stackingBoundary).map
            ((FoamCat.reglue (Equiv.sumComm _ _)).map_id _).symm)
      · rw [Mat_.id_apply_of_ne _ _ _ (fun h => hl (congrArg Prod.snd h)),
          Mat_.id_apply_of_ne _ _ _ hl]
        simp [stackHom, Pairing.map_zero_right]
    · rw [Mat_.id_apply_of_ne _ _ _ (fun h => hj (congrArg Prod.fst h)),
        Mat_.id_apply_of_ne _ _ _ hj]
      simp [stackHom, Pairing.map_zero_left]
  have hsgnAB : (Placed.stack A B).complex.sgn (i₁, j₁) (i₂, j₂) =
      stackHom (A.complex.sgn i₁ i₂) (B.complex.sgn j₁ j₂) := by
    simp only [Cx.sgn]
    by_cases hi : i₁ = i₂
    · subst i₂
      by_cases hj : j₁ = j₂
      · subst j₂
        simp only [Mat_.id_apply_self, Units.smul_def, stackHom_zsmul_left, stackHom_zsmul_right]
        have hstackid : stackHom (𝟙 (A.complex.X.X i₁)) (𝟙 (B.complex.X.X j₁)) =
            𝟙 (stackObj (A.complex.X.X i₁) (B.complex.X.X j₁)) := by
          simp only [stackHom, Pairing.map_id]
          exact (congrArg (FoamCat.reindex Placed.stackingBoundary).map
            ((FoamCat.reglue (Equiv.sumComm _ _)).map_id _)).trans
              ((FoamCat.reindex Placed.stackingBoundary).map_id _)
        rw [hstackid, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_comm]
        rfl
      · rw [Mat_.id_apply_of_ne _ _ _ (fun h => hj (congrArg Prod.snd h)),
          Mat_.id_apply_of_ne _ _ _ hj, smul_zero, smul_zero]
        simp [stackHom, Pairing.map_zero_right]
    · rw [Mat_.id_apply_of_ne _ _ _ (fun h => hi (congrArg Prod.fst h)),
        Mat_.id_apply_of_ne _ _ _ hi, smul_zero, smul_zero]
      simp [stackHom, Pairing.map_zero_left]
  have hL : (Placed.stack (Placed.stack A B) C).complex.d ((i₁, j₁), l₁) ((i₂, j₂), l₂) =
      (stackHom (stackHom (A.complex.d i₁ i₂) ((𝟙 B.complex.X) j₁ j₂)) ((𝟙 C.complex.X) l₁ l₂) +
        stackHom (stackHom (A.complex.sgn i₁ i₂) (B.complex.d j₁ j₂)) ((𝟙 C.complex.X) l₁ l₂)) +
        stackHom (stackHom (A.complex.sgn i₁ i₂) (B.complex.sgn j₁ j₂)) (C.complex.d l₁ l₂) := by
    rw [stack_d_eq (U := Placed.stack A B) (V := C), stack_d_eq (U := A) (V := B),
      hsgnAB, stackHom_add_left]
  have hR : (Placed.stack A (Placed.stack B C)).complex.d (i₁, (j₁, l₁)) (i₂, (j₂, l₂)) =
      stackHom (A.complex.d i₁ i₂) (stackHom ((𝟙 B.complex.X) j₁ j₂) ((𝟙 C.complex.X) l₁ l₂)) +
        (stackHom (A.complex.sgn i₁ i₂) (stackHom (B.complex.d j₁ j₂) ((𝟙 C.complex.X) l₁ l₂)) +
          stackHom (A.complex.sgn i₁ i₂) (stackHom (B.complex.sgn j₁ j₂) (C.complex.d l₁ l₂))) := by
    rw [stack_d_eq (U := A) (V := Placed.stack B C), stack_d_eq (U := B) (V := C),
      hBCid, stackHom_add_right]
  rw [hL, hR, Preadditive.add_comp, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add, stackAssocRecut_natural, stackAssocRecut_natural,
    stackAssocRecut_natural, add_assoc]

/-- Associativity of `Placed.stack` as an explicit `CubeRecut` with no sign changes. -/
def stackAssoc (A B C : Diagram P k (Fin 4)) :
    MovieTool.CubeRecut (Placed.stack (Placed.stack A B) C).complex
      (Placed.stack A (Placed.stack B C)).complex where
  vertex := Equiv.prodAssoc _ _ _
  term p := stackAssocRecut (A.complex.X.X p.1.1) (B.complex.X.X p.1.2) (C.complex.X.X p.2)
  degree _ := (add_assoc _ _ _).symm
  edge := fun ⟨⟨i₁, j₁⟩, l₁⟩ ⟨⟨i₂, j₂⟩, l₂⟩ => stackAssoc_edge i₁ i₂ j₁ j₂ l₁ l₂

/-- Stack associativity evaluates to `+1` on `ThroughTest` in both directions. -/
theorem stackAssoc_entry {A B C : Diagram P k (Fin 4)}
    (uA : ThroughTest A) (uB : ThroughTest B) (uC : ThroughTest C) :
    ((uA.stack uB).stack uC).entry (uA.stack (uB.stack uC)) (stackAssoc A B C).iso.hom.f = 1 ∧
    (uA.stack (uB.stack uC)).entry ((uA.stack uB).stack uC) (stackAssoc A B C).iso.inv.f = 1 := by
  have hf : ((uA.stack uB).stack uC).entry (uA.stack (uB.stack uC))
      (stackAssoc A B C).iso.hom.f = 1 :=
    ThroughTest.entry_of_webRecut ((uA.stack uB).stack uC) (uA.stack (uB.stack uC))
      (stackAssoc A B C).iso.hom.f
      (stackAssocRecut (A.complex.X.X uA.index) (B.complex.X.X uB.index) (C.complex.X.X uC.index))
      ((stackAssoc A B C).matrix_vertex ((uA.index, uB.index), uC.index))
  have hb : (uA.stack (uB.stack uC)).entry ((uA.stack uB).stack uC)
      (stackAssoc A B C).iso.inv.f = 1 := by
    have hprod := (((uA.stack uB).stack uC).entry_equiv (uA.stack (uB.stack uC))
      (Cx.HEquiv.ofIso (stackAssoc A B C).iso)).1
    change ((uA.stack uB).stack uC).entry (uA.stack (uB.stack uC)) (stackAssoc A B C).iso.hom.f *
      (uA.stack (uB.stack uC)).entry ((uA.stack uB).stack uC) (stackAssoc A B C).iso.inv.f = 1
      at hprod
    rwa [hf, one_mul] at hprod
  exact ⟨hf, hb⟩

/-! ### Building Block 2: Disjoint crossing exchange (`crossing 0 p` vs `crossing 2 q`) -/

/-- Canonical `Bool` index equivalence for `Placed.crossing a positive`. -/
def crossingIdx (a : Fin 3) (positive : Bool) :
    Bool ≃ (Placed.crossing (P := P) (k := k) a positive).complex.X.ι :=
  match positive with
  | true => Equiv.refl Bool
  | false => Equiv.refl Bool

/-- Canonical `Bool × Bool` index equivalence for two stacked `Placed.crossing` layers. -/
def pairIdx (a b : Fin 3) (pa pb : Bool) :
    Bool × Bool ≃ (Placed.stack (Placed.crossing (P := P) (k := k) a pa)
      (Placed.crossing b pb)).complex.X.ι :=
  (crossingIdx a pa).prodCongr (crossingIdx b pb)

/-- The 4-arc resolution web of two disjoint crossings at sites 0 and 2. -/
def baseExchangeWeb (t0 t2 : Bool) : Web (Fin 4) (Fin 4) :=
  ⟨(if t0 then Equiv.swap 0 1 else 1) * (if t2 then Equiv.swap 2 3 else 1),
    Function.Embedding.refl _⟩

/-- Degree contribution of a signed crossing at its Boolean vertex. -/
def crossDeg (positive b : Bool) : ℤ :=
  if positive then (if b then 0 else -1) else (if b then 1 else 0)

/-- Turnback smoothing bit of a signed crossing. -/
def crossTurn (positive b : Bool) : Bool := if positive then !b else b

/-- Four-arc foam object for the common two-crossing resolution `(i, j)`. -/
abbrev baseExchangeObj (p q i j : Bool) : FoamCat P k (Fin 4) :=
  ⟨Fin 4, baseExchangeWeb (crossTurn p i) (crossTurn q j), crossDeg p i + crossDeg q j⟩

private theorem foam_zsmul_val {C : Type} {X Y : FoamCat P k C} (n : ℤ) (f : X ⟶ Y) :
    (n • f).val = n • f.val := rfl

private theorem baseExchangeWeb_surgery0 (t0 t2 : Bool) :
    (baseExchangeWeb t0 t2).surgery (0 : Fin 4) (1 : Fin 4) = baseExchangeWeb (!t0) t2 := by
  cases t0 <;> cases t2 <;> apply Web.ext <;> first | rfl | decide

private theorem baseExchangeWeb_surgery2 (t0 t2 : Bool) :
    (baseExchangeWeb t0 t2).surgery (2 : Fin 4) (3 : Fin 4) = baseExchangeWeb t0 (!t2) := by
  cases t0 <;> cases t2 <;> apply Web.ext <;> first | rfl | decide

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem baseExchange_saddle0_eq (p q j : Bool) :
    (baseExchangeObj (P := P) (k := k) p q false j).surgery (0 : Fin 4) (1 : Fin 4) =
      baseExchangeObj p q true j := by
  dsimp [FoamCat.surgery, baseExchangeObj]
  congr 1
  · cases p <;> simp [crossTurn, baseExchangeWeb_surgery0]
  · cases p <;> cases q <;> cases j <;> simp [crossDeg]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem baseExchange_saddle2_eq (p q i : Bool) :
    (baseExchangeObj (P := P) (k := k) p q i false).surgery (2 : Fin 4) (3 : Fin 4) =
      baseExchangeObj p q i true := by
  dsimp [FoamCat.surgery, baseExchangeObj]
  congr 1
  · cases q <;> simp [crossTurn, baseExchangeWeb_surgery2]
  · cases p <;> cases q <;> cases i <;> simp [crossDeg]

/-- Differential of the 4-arc common two-crossing complex. -/
def baseExchangeD (p q : Bool) (u v : Bool × Bool) :
    baseExchangeObj (P := P) (k := k) p q u.1 u.2 ⟶ baseExchangeObj p q v.1 v.2 :=
  match u, v with
  | (false, j₁), (true, j₂) =>
    if h : j₁ = j₂ then
      (baseExchangeObj p q false j₁).saddle (a := (0 : Fin 4)) (a' := (1 : Fin 4))
          (by decide : (0 : Fin 4) ≠ 1) ≫
        eqToHom (by subst h; exact baseExchange_saddle0_eq p q j₁)
    else 0
  | (i₁, false), (i₂, true) =>
    if h : i₁ = i₂ then
      (crossDeg p i₁).negOnePow •
        ((baseExchangeObj p q i₁ false).saddle (a := (2 : Fin 4)) (a' := (3 : Fin 4))
            (by decide : (2 : Fin 4) ≠ 3) ≫
          eqToHom (by subst h; exact baseExchange_saddle2_eq p q i₁))
    else 0
  | _, _ => 0

private theorem saddle_eqToHom_val {W₁ W₂ : Web (Fin 4) (Fin 4)} {n₁ n₂ : ℤ}
    (a b : Fin 4) (hab : a ≠ b) (hw : W₁.surgery a b = W₂) (hn : n₁ + 1 = n₂)
    (heq : (⟨Fin 4, W₁, n₁⟩ : FoamCat P k (Fin 4)).surgery a b = ⟨Fin 4, W₂, n₂⟩) :
    ((⟨Fin 4, W₁, n₁⟩ : FoamCat P k (Fin 4)).saddle hab ≫ eqToHom heq).val =
      W₁.saddleMat P a b :=
  comp_eqToHom_sameE ((⟨Fin 4, W₁, n₁⟩ : FoamCat P k (Fin 4)).saddle hab) hw hn heq

/-- The 4-arc common two-crossing complex for `(0, p)` and `(2, q)`. -/
def baseExchangeCx (p q : Bool) : Cx (FoamCat P k (Fin 4)) where
  X := ⟨Bool × Bool, fun u => baseExchangeObj p q u.1 u.2⟩
  deg u := crossDeg p u.1 + crossDeg q u.2
  d := baseExchangeD p q
  d_deg := by
    rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ hn
    all_goals simp only [baseExchangeD, reduceCtorEq, ↓reduceDIte, ne_eq, not_true_eq_false] at hn
    all_goals cases p <;> cases q <;> simp [crossDeg]
  d_comp_d := by
    refine Mat_.hom_ext _ _ fun u v => ?_
    rw [Mat_.comp_apply, Fintype.sum_prod_type]
    rcases u with ⟨(_ | _), (_ | _)⟩ <;> rcases v with ⟨(_ | _), (_ | _)⟩
    all_goals simp only [Fintype.sum_bool, baseExchangeD, reduceCtorEq, ↓reduceDIte,
      Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
    all_goals try rfl
    apply FoamCat.hom_ext
    have hs1 : (crossDeg p false + 1 = crossDeg p true) := by cases p <;> decide
    have hneg : (crossDeg p true).negOnePow = -(crossDeg p false).negOnePow := by
      rw [← hs1, Int.negOnePow_add, Int.negOnePow_one, mul_neg, mul_one]
    have hcomp1 : ((baseExchangeObj (P := P) (k := k) p q false false).saddle
        (a := (0 : Fin 4)) (a' := (1 : Fin 4)) (by decide : (0 : Fin 4) ≠ 1) ≫
        eqToHom (baseExchange_saddle0_eq p q false) ≫
        ((crossDeg p true).negOnePow •
          ((baseExchangeObj p q true false).saddle
            (a := (2 : Fin 4)) (a' := (3 : Fin 4)) (by decide : (2 : Fin 4) ≠ 3) ≫
            eqToHom (baseExchange_saddle2_eq p q true)))).val =
        ((crossDeg p true).negOnePow : ℤ) •
          ((baseExchangeWeb (crossTurn p false) (crossTurn q false)).saddleMat P 0 1 ⬝
            (baseExchangeWeb (crossTurn p true) (crossTurn q false)).saddleMat P 2 3) := by
      rw [Units.smul_def, Preadditive.comp_zsmul, Preadditive.comp_zsmul, foam_zsmul_val]
      congr 1
      rw [← Category.assoc, FoamCat.comp_val,
        saddle_eqToHom_val 0 1 (by decide : (0 : Fin 4) ≠ 1)
          (by cases p <;> simp [crossTurn, baseExchangeWeb_surgery0])
          (by cases p <;> cases q <;> simp [crossDeg]) (baseExchange_saddle0_eq p q false),
        saddle_eqToHom_val 2 3 (by decide : (2 : Fin 4) ≠ 3)
          (by cases q <;> simp [crossTurn, baseExchangeWeb_surgery2])
          (by cases p <;> cases q <;> simp [crossDeg]) (baseExchange_saddle2_eq p q true)]
    have hcomp2 : (((crossDeg p false).negOnePow •
        ((baseExchangeObj (P := P) (k := k) p q false false).saddle
          (a := (2 : Fin 4)) (a' := (3 : Fin 4)) (by decide : (2 : Fin 4) ≠ 3) ≫
          eqToHom (baseExchange_saddle2_eq p q false))) ≫
        ((baseExchangeObj p q false true).saddle
          (a := (0 : Fin 4)) (a' := (1 : Fin 4)) (by decide : (0 : Fin 4) ≠ 1) ≫
          eqToHom (baseExchange_saddle0_eq p q true))).val =
        ((crossDeg p false).negOnePow : ℤ) •
          ((baseExchangeWeb (crossTurn p false) (crossTurn q false)).saddleMat P 2 3 ⬝
            (baseExchangeWeb (crossTurn p false) (crossTurn q true)).saddleMat P 0 1) := by
      rw [Units.smul_def, Preadditive.zsmul_comp, foam_zsmul_val]
      congr 1
      rw [FoamCat.comp_val,
        saddle_eqToHom_val 2 3 (by decide : (2 : Fin 4) ≠ 3)
          (by cases q <;> simp [crossTurn, baseExchangeWeb_surgery2])
          (by cases p <;> cases q <;> simp [crossDeg]) (baseExchange_saddle2_eq p q false),
        saddle_eqToHom_val 0 1 (by decide : (0 : Fin 4) ≠ 1)
          (by cases p <;> simp [crossTurn, baseExchangeWeb_surgery0])
          (by cases p <;> cases q <;> simp [crossDeg]) (baseExchange_saddle0_eq p q true)]
    rw [FoamCat.add_val, Category.assoc, hcomp1, hcomp2, hneg]
    change _ = (0 : Matrix (Fin 4 → Bool) (Fin 4 → Bool) R)
    ext σ τ
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply]
    simp only [zsmul_eq_mul, Units.val_neg, Int.cast_neg, Web.saddleMat,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hst : σ = τ
    · subst τ
      simp only [ite_true]
      have hadm : ∀ a b : Bool, (baseExchangeWeb a b).Adm σ := fun a b => by
        intro x hx; exact (hx ⟨x, rfl⟩).elim
      simp only [hadm, true_and]
      by_cases h01 : σ 0 = σ 1 <;> by_cases h23 : σ 2 = σ 3 <;>
        simp only [h01, h23, Web.chi_pos, Web.chi_neg, not_false_eq_true, one_mul, zero_mul,
          mul_zero, add_zero]
      ring
    · simp only [hst, ite_false, mul_zero, add_zero]

/-- Four-fold option type over `Fin 4` used by the exchange subdivisions. -/
abbrev ExchArcs := Option (Option (Option (Option (Fin 4))))

/-- Fixed arc bijection for `crossing 0 ⋆ crossing 2`. -/
def exchMap02 : ExchArcs → Fin 4 ⊕ Fin 4
  | some (some (some (some 0))) => .inl 0
  | some (some (some (some 1))) => .inr 1
  | some (some (some (some 2))) => .inl 2
  | some (some (some (some 3))) => .inr 3
  | some (some (some none)) => .inl 1
  | some (some none) => .inr 0
  | some none => .inr 2
  | none => .inl 3

/-- Fixed arc bijection for `crossing 2 ⋆ crossing 0`. -/
def exchMap20 : ExchArcs → Fin 4 ⊕ Fin 4
  | some (some (some (some 0))) => .inl 0
  | some (some (some (some 1))) => .inr 1
  | some (some (some (some 2))) => .inl 2
  | some (some (some (some 3))) => .inr 3
  | some (some (some none)) => .inr 0
  | some (some none) => .inl 1
  | some none => .inl 3
  | none => .inr 2

/-- Inverse of `exchMap02`. -/
def exchInv02 : Fin 4 ⊕ Fin 4 → ExchArcs
  | .inl 0 => some (some (some (some 0)))
  | .inr 1 => some (some (some (some 1)))
  | .inl 2 => some (some (some (some 2)))
  | .inr 3 => some (some (some (some 3)))
  | .inl 1 => some (some (some none))
  | .inr 0 => some (some none)
  | .inr 2 => some none
  | .inl 3 => none

/-- Inverse of `exchMap20`. -/
def exchInv20 : Fin 4 ⊕ Fin 4 → ExchArcs
  | .inl 0 => some (some (some (some 0)))
  | .inr 1 => some (some (some (some 1)))
  | .inl 2 => some (some (some (some 2)))
  | .inr 3 => some (some (some (some 3)))
  | .inr 0 => some (some (some none))
  | .inl 1 => some (some none)
  | .inl 3 => some none
  | .inr 2 => none

/-- Equivalence of arc labels for `crossing 0 ⋆ crossing 2`. -/
def exchEquiv02 : ExchArcs ≃ Fin 4 ⊕ Fin 4 where
  toFun := exchMap02
  invFun := exchInv02
  left_inv := by decide
  right_inv := by decide

/-- Equivalence of arc labels for `crossing 2 ⋆ crossing 0`. -/
def exchEquiv20 : ExchArcs ≃ Fin 4 ⊕ Fin 4 where
  toFun := exchMap20
  invFun := exchInv20
  left_inv := by decide
  right_inv := by decide

/-- Four subdivisions realizing `crossing 0 ⋆ crossing 2` from `baseExchangeWeb`. -/
def exchSubdiv02 (t0 t2 : Bool) : Web (Fin 4) ExchArcs :=
  let w1 := (baseExchangeWeb t0 t2).subdivide 1
  let w2 := w1.subdivide (if t0 then none else some 0)
  let w3 := w2.subdivide (some (some 2))
  w3.subdivide (if t2 then none else some (some (some 3)))

/-- Four subdivisions realizing `crossing 2 ⋆ crossing 0` from `baseExchangeWeb`. -/
def exchSubdiv20 (t0 t2 : Bool) : Web (Fin 4) ExchArcs :=
  let w1 := (baseExchangeWeb t0 t2).subdivide 0
  let w2 := w1.subdivide (if t0 then none else some 1)
  let w3 := w2.subdivide (some (some 3))
  w3.subdivide (if t2 then none else some (some (some 2)))

private def crossingNext (a : Fin 3) (t : Bool) (c : Fin 4) : Fin 4 :=
  if t then Equiv.swap a.castSucc a.succ c else c

private def stackPairNext (a b : Fin 3) (ta tb : Bool) : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4
  | .inl c => .inr (crossingNext b tb c)
  | .inr c => .inl (crossingNext a ta c)

private theorem exch02_next_eq (t0 t2 : Bool) (p : ExchArcs) :
    stackPairNext 0 2 t0 t2 (exchMap02 p) = exchMap02 ((exchSubdiv02 t0 t2).next p) := by
  decide +revert

private theorem exch20_next_eq (t0 t2 : Bool) (p : ExchArcs) :
    stackPairNext 2 0 t2 t0 (exchMap20 p) = exchMap20 ((exchSubdiv20 t0 t2).next p) := by
  decide +revert

private theorem exch02_out_eq (t0 t2 : Bool) (c : Fin 4) :
    exchMap02 ((exchSubdiv02 t0 t2).out c) =
      if c.val % 2 = 0 then .inl c else .inr c := by
  decide +revert

private theorem exch20_out_eq (t0 t2 : Bool) (c : Fin 4) :
    exchMap20 ((exchSubdiv20 t0 t2).out c) =
      if c.val % 2 = 0 then .inl c else .inr c := by
  decide +revert

private theorem crossing_vertex_obj (a : Fin 3) (positive b : Bool) :
    (Placed.crossing (P := P) (k := k) a positive).complex.X.X (crossingIdx a positive b) =
      ⟨Fin 4, ⟨if crossTurn positive b then Equiv.swap a.castSucc a.succ else 1,
        Function.Embedding.refl _⟩, crossDeg positive b⟩ := by
  cases positive <;> cases b
  all_goals simp [Placed.crossing, crossingIdx, Diagram.complex, FoamCat.posCrossing,
    FoamCat.negCrossing, Cx.twoTerm, Cx.twoTermX, FoamCat.surgery, FoamCat.shiftBy,
    Placed.smoothing, Web.surgery, crossTurn, crossDeg]

/-- Concrete 8-arc object of two stacked crossings. -/
def pairStackObj (a b : Fin 3) (pa pb i j : Bool) : FoamCat P k (Fin 4) :=
  ⟨Fin 4 ⊕ Fin 4,
    stackWeb (⟨if crossTurn pa i then Equiv.swap a.castSucc a.succ else 1,
        Function.Embedding.refl _⟩ : Web (Fin 4) (Fin 4))
      ⟨if crossTurn pb j then Equiv.swap b.castSucc b.succ else 1,
        Function.Embedding.refl _⟩,
    crossDeg pa i + crossDeg pb j⟩

/-- Vertex object identification for two stacked `Placed.crossing` layers. -/
theorem pairStack_vertex_obj (a b : Fin 3) (pa pb i j : Bool) :
    (Placed.stack (Placed.crossing (P := P) (k := k) a pa)
      (Placed.crossing b pb)).complex.X.X (pairIdx a b pa pb (i, j)) =
      pairStackObj a b pa pb i j := by
  change stackObj ((Placed.crossing a pa).complex.X.X (crossingIdx a pa i))
    ((Placed.crossing b pb).complex.X.X (crossingIdx b pb j)) = _
  rw [crossing_vertex_obj, crossing_vertex_obj]
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem exch02_web_eq (p q i j : Bool) :
    (exchSubdiv02 (crossTurn p i) (crossTurn q j)).relabel exchEquiv02 =
      (pairStackObj (P := P) (k := k) 0 2 p q i j).web := by
  apply Web.ext
  · apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := exchEquiv02.surjective x
    rw [Web.relabel_next, Equiv.symm_apply_apply]
    have h1 := exch02_next_eq (crossTurn p i) (crossTurn q j) y
    have h2 : (pairStackObj (P := P) (k := k) 0 2 p q i j).web.next (exchMap02 y) =
        stackPairNext 0 2 (crossTurn p i) (crossTurn q j) (exchMap02 y) := by
      cases h : exchMap02 y with
      | inl c => exact (stackWeb_next_inl_out _ _ c).trans (by cases crossTurn q j <;> rfl)
      | inr c => exact (stackWeb_next_inr_out _ _ c).trans (by cases crossTurn p i <;> rfl)
    exact h1.symm.trans h2.symm
  · apply Function.Embedding.ext
    intro c
    rw [Web.relabel_out]
    exact (exch02_out_eq (crossTurn p i) (crossTurn q j) c).trans (by fin_cases c <;> rfl)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem exch20_web_eq (p q i j : Bool) :
    (exchSubdiv20 (crossTurn p i) (crossTurn q j)).relabel exchEquiv20 =
      (pairStackObj (P := P) (k := k) 2 0 q p j i).web := by
  apply Web.ext
  · apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := exchEquiv20.surjective x
    rw [Web.relabel_next, Equiv.symm_apply_apply]
    have h1 := exch20_next_eq (crossTurn p i) (crossTurn q j) y
    have h2 : (pairStackObj (P := P) (k := k) 2 0 q p j i).web.next (exchMap20 y) =
        stackPairNext 2 0 (crossTurn q j) (crossTurn p i) (exchMap20 y) := by
      cases h : exchMap20 y with
      | inl c => exact (stackWeb_next_inl_out _ _ c).trans (by cases crossTurn p i <;> rfl)
      | inr c => exact (stackWeb_next_inr_out _ _ c).trans (by cases crossTurn q j <;> rfl)
    exact h1.symm.trans h2.symm
  · apply Function.Embedding.ext
    intro c
    rw [Web.relabel_out]
    exact (exch20_out_eq (crossTurn p i) (crossTurn q j) c).trans (by fin_cases c <;> rfl)

/-- Finite 4-subdivision recut from `baseExchangeObj` to `pairStackObj 0 2`. -/
def baseTo02PairRecut (p q i j : Bool) :
    FoamCat.WebRecut (baseExchangeObj (P := P) (k := k) p q i j)
      (pairStackObj 0 2 p q i j) :=
  let X0 := baseExchangeObj (P := P) (k := k) p q i j
  let t0 := crossTurn p i
  let t2 := crossTurn q j
  let X1 := X0.subdivide (1 : Fin 4)
  let X2 := X1.subdivide (if t0 then (none : Option (Fin 4)) else some (0 : Fin 4))
  let X3 := X2.subdivide (some (some (2 : Fin 4)))
  let X4 := X3.subdivide (if t2 then (none : Option (Option (Option (Fin 4))))
    else some (some (some (3 : Fin 4))))
  (FoamCat.WebRecut.subdivide X0 (1 : Fin 4))
    |>.then (.subdivide X1 (if t0 then (none : Option (Fin 4)) else some (0 : Fin 4)))
    |>.then (.subdivide X2 (some (some (2 : Fin 4))))
    |>.then (.subdivide X3 (if t2 then (none : Option (Option (Option (Fin 4))))
      else some (some (some (3 : Fin 4)))))
    |>.then (.relabel X4 exchEquiv02)
    |>.then (.identify (by
      dsimp [X4, X3, X2, X1, X0, t0, t2, FoamCat.relabel, FoamCat.subdivide, baseExchangeObj,
        pairStackObj]
      exact congrArg (fun W => (⟨Fin 4 ⊕ Fin 4, W, crossDeg p i + crossDeg q j⟩ :
        FoamCat P k (Fin 4))) (exch02_web_eq (P := P) (k := k) p q i j)))

/-- Finite 4-subdivision recut from `baseExchangeObj` to `pairStackObj 2 0`. -/
def baseTo20PairRecut (p q i j : Bool) :
    FoamCat.WebRecut (baseExchangeObj (P := P) (k := k) p q i j)
      (pairStackObj 2 0 q p j i) :=
  let X0 := baseExchangeObj (P := P) (k := k) p q i j
  let t0 := crossTurn p i
  let t2 := crossTurn q j
  let X1 := X0.subdivide (0 : Fin 4)
  let X2 := X1.subdivide (if t0 then (none : Option (Fin 4)) else some (1 : Fin 4))
  let X3 := X2.subdivide (some (some (3 : Fin 4)))
  let X4 := X3.subdivide (if t2 then (none : Option (Option (Option (Fin 4))))
    else some (some (some (2 : Fin 4))))
  (FoamCat.WebRecut.subdivide X0 (0 : Fin 4))
    |>.then (.subdivide X1 (if t0 then (none : Option (Fin 4)) else some (1 : Fin 4)))
    |>.then (.subdivide X2 (some (some (3 : Fin 4))))
    |>.then (.subdivide X3 (if t2 then (none : Option (Option (Option (Fin 4))))
      else some (some (some (2 : Fin 4)))))
    |>.then (.relabel X4 exchEquiv20)
    |>.then (.identify (by
      dsimp [X4, X3, X2, X1, X0, t0, t2, FoamCat.relabel, FoamCat.subdivide, baseExchangeObj,
        pairStackObj]
      congr 1
      · exact exch20_web_eq (P := P) (k := k) p q i j
      · exact add_comm _ _))

/-- Finite 4-subdivision recut into the actual `crossing 0 ⋆ crossing 2` vertex. -/
def baseTo02Recut (p q i j : Bool) :
    FoamCat.WebRecut (baseExchangeObj (P := P) (k := k) p q i j)
      ((Placed.stack (Placed.crossing 0 p) (Placed.crossing 2 q)).complex.X.X
        (pairIdx 0 2 p q (i, j))) :=
  (baseTo02PairRecut p q i j).then (.identify (pairStack_vertex_obj 0 2 p q i j).symm)

/-- Finite 4-subdivision recut into the actual `crossing 2 ⋆ crossing 0` vertex. -/
def baseTo20Recut (p q i j : Bool) :
    FoamCat.WebRecut (baseExchangeObj (P := P) (k := k) p q i j)
      ((Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex.X.X
        (pairIdx 2 0 q p (j, i))) :=
  (baseTo20PairRecut p q i j).then (.identify (pairStack_vertex_obj 2 0 q p j i).symm)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem eqRec_sameE {C E : Type} [Fintype E] [DecidableEq E]
    {W₁ W₂ : Web C E} {n₁ n₂ : ℤ} (hw : W₁ = W₂) (hn : n₁ = n₂)
    (h : (⟨E, W₁, n₁⟩ : FoamCat P k C) = ⟨E, W₂, n₂⟩) (σ : E → Bool) :
    (h ▸ σ : (⟨E, W₂, n₂⟩ : FoamCat P k C).E → Bool) = σ := by
  subst hw; subst hn; rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem exch02_transport_val (p q i j : Bool) (σ : Fin 4 → Bool) (x : Fin 4 ⊕ Fin 4) :
    webRecutTransport (baseTo02PairRecut (P := P) (k := k) p q i j) σ x =
      match x with
      | .inl 0 => σ 0
      | .inr 0 => if crossTurn p i then σ 1 else σ 0
      | .inl 1 => σ 1
      | .inr 1 => σ 1
      | .inl 2 => σ 2
      | .inr 2 => σ 2
      | .inl 3 => if crossTurn q j then σ 2 else σ 3
      | .inr 3 => σ 3 := by
  unfold baseTo02PairRecut
  dsimp only [webRecutTransport, webRecutMaps, Function.comp_apply]
  rw [eqRec_sameE (exch02_web_eq (P := P) (k := k) p q i j) rfl]
  cases p <;> cases q <;> cases i <;> cases j <;> rcases x with (c | c) <;> fin_cases c
  all_goals rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem exch20_transport_val (p q i j : Bool) (σ : Fin 4 → Bool) (x : Fin 4 ⊕ Fin 4) :
    webRecutTransport (baseTo20PairRecut (P := P) (k := k) p q i j) σ x =
      match x with
      | .inl 0 => σ 0
      | .inr 0 => σ 0
      | .inl 1 => if crossTurn p i then σ 0 else σ 1
      | .inr 1 => σ 1
      | .inl 2 => σ 2
      | .inr 2 => if crossTurn q j then σ 3 else σ 2
      | .inl 3 => σ 3
      | .inr 3 => σ 3 := by
  unfold baseTo20PairRecut
  dsimp only [webRecutTransport, webRecutMaps, Function.comp_apply]
  rw [eqRec_sameE (exch20_web_eq (P := P) (k := k) p q i j) (add_comm _ _)]
  cases p <;> cases q <;> cases i <;> cases j <;> rcases x with (c | c) <;> fin_cases c
  all_goals rfl

private theorem crossing_d_val_local (a : Fin 3) (p : Bool) :
    (eqToHom (crossing_vertex_obj (P := P) (k := k) a p false).symm ≫
      (Placed.crossing a p).complex.d (crossingIdx a p false) (crossingIdx a p true) ≫
      eqToHom (crossing_vertex_obj a p true)).val =
      (⟨if crossTurn p false then Equiv.swap a.castSucc a.succ else 1,
        Function.Embedding.refl _⟩ : Web (Fin 4) (Fin 4)).saddleMat P a.castSucc a.succ := by
  cases p
  · have h1 : (crossing_vertex_obj (P := P) (k := k) a false false).symm = rfl := rfl
    have h2 : crossing_vertex_obj (P := P) (k := k) a false true = rfl := rfl
    rw [h1, h2, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · have h1 : (crossing_vertex_obj (P := P) (k := k) a true false).symm = rfl := rfl
    rw [h1, eqToHom_refl, Category.id_comp]
    have h2 : ((Placed.crossing (P := P) (k := k) a true).complex.d (crossingIdx a true false)
        (crossingIdx a true true) ≫ eqToHom (crossing_vertex_obj a true true)).val =
        ((Placed.crossing (P := P) (k := k) a true).complex.d (crossingIdx a true false)
        (crossingIdx a true true)).val :=
      comp_eqToHom_sameE _ (by simp [FoamCat.shiftBy, Placed.smoothing, Web.surgery, crossTurn])
        (by simp [FoamCat.shiftBy, Placed.smoothing, crossDeg]) _
    rw [h2]
    rfl

private theorem crossing_d_zero_local (a : Fin 3) (p i j : Bool) (h : ¬(i = false ∧ j = true)) :
    (Placed.crossing (P := P) (k := k) a p).complex.d
      (crossingIdx a p i) (crossingIdx a p j) = 0 := by
  cases p <;> cases i <;> cases j
  all_goals first | exact (h ⟨rfl, rfl⟩).elim | rfl

private theorem crossing_deg_local (a : Fin 3) (p i : Bool) :
    (Placed.crossing (P := P) (k := k) a p).complex.deg (crossingIdx a p i) = crossDeg p i := by
  cases p <;> cases i <;> rfl

private theorem stackHom_conj_local {X₀ X₁ Y₀ Y₁ X₀' X₁' Y₀' Y₁' : FoamCat P k (Fin 4)}
    (hx₀ : X₀ = X₀') (hx₁ : X₁ = X₁') (hy₀ : Y₀ = Y₀') (hy₁ : Y₁ = Y₁')
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) :
    eqToHom (congrArg₂ stackObj hx₀ hy₀).symm ≫ stackHom f g ≫
      eqToHom (congrArg₂ stackObj hx₁ hy₁) =
    stackHom (eqToHom hx₀.symm ≫ f ≫ eqToHom hx₁) (eqToHom hy₀.symm ≫ g ≫ eqToHom hy₁) := by
  subst hx₀; subst hx₁; subst hy₀; subst hy₁
  simp

private theorem conj_id_local {C : Type} {X X' : FoamCat P k C} (h : X = X') :
    eqToHom h.symm ≫ 𝟙 X ≫ eqToHom h = 𝟙 X' := by
  subst h; simp

private theorem conj_zsmul_id_local {C : Type} {X X' : FoamCat P k C} (n : ℤ) (h : X = X') :
    eqToHom h.symm ≫ (n • 𝟙 X) ≫ eqToHom h = n • 𝟙 X' := by
  subst h; simp

private theorem stack_d_conj_left {U V : Diagram P k (Fin 4)}
    {i₁ i₂ : U.complex.X.ι} {j : V.complex.X.ι}
    {E : Type} [Fintype E] [DecidableEq E] {W₁ W₂ : Web (Fin 4) E} {n₁ n₂ : ℤ}
    {Y : FoamCat P k (Fin 4)}
    (h₁ : U.complex.X.X i₁ = ⟨E, W₁, n₁⟩) (h₂ : U.complex.X.X i₂ = ⟨E, W₂, n₂⟩)
    (hY : V.complex.X.X j = Y)
    (hV : V.complex.d j j = 0)
    (a b : E)
    (hf : (eqToHom h₁.symm ≫ U.complex.d i₁ i₂ ≫ eqToHom h₂).val = W₁.saddleMat P a b) :
    (eqToHom (congrArg₂ stackObj h₁ hY).symm ≫
      (Placed.stack U V).complex.d (i₁, j) (i₂, j) ≫
      eqToHom (congrArg₂ stackObj h₂ hY)).val =
    (stackObj (⟨E, W₁, n₁⟩ : FoamCat P k (Fin 4)) Y).web.saddleMat P (.inl a) (.inl b) := by
  rw [stack_d_eq, hV]
  simp only [stackHom, Pairing.map_zero_right, Functor.map_zero, add_zero, Mat_.id_apply_self]
  change (eqToHom (congrArg₂ stackObj h₁ hY).symm ≫
    stackHom (U.complex.d i₁ i₂) (𝟙 (V.complex.X.X j)) ≫
    eqToHom (congrArg₂ stackObj h₂ hY)).val = _
  rw [stackHom_conj_local h₁ h₂ hY hY, conj_id_local]
  change (stackObj (⟨E, W₁, n₁⟩ : FoamCat P k (Fin 4)) Y).web.proj ⬝
    Web.tmul (eqToHom h₁.symm ≫ U.complex.d i₁ i₂ ≫ eqToHom h₂).val Y.web.proj = _
  rw [hf]
  ext σ τ
  simp only [Web.proj, Web.saddleMat, Web.tmul, Matrix.diagonal_mul, Matrix.diagonal_apply]
  by_cases hst : σ = τ
  · subst τ
    simp only [ite_true]
    by_cases hA : (stackObj (⟨E, W₁, n₁⟩ : FoamCat P k (Fin 4)) Y).web.Adm σ
    · have hL : W₁.Adm (σ ∘ Sum.inl) := stackWeb_adm_left hA
      have hR : Y.web.Adm (σ ∘ Sum.inr) := stackWeb_adm_right hA
      simp [Web.chi, hA, hL, hR]
    · simp [Web.chi, hA]
  · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
      by_contra h
      push Not at h
      exact hst (funext fun | .inl x => congrFun h.1 x | .inr x => congrFun h.2 x)
    rcases hne with h | h <;> simp [hst, h]

private theorem stack_d_conj_right {U V : Diagram P k (Fin 4)}
    {i : U.complex.X.ι} {j₁ j₂ : V.complex.X.ι}
    {X : FoamCat P k (Fin 4)}
    {F : Type} [Fintype F] [DecidableEq F] {W₁ W₂ : Web (Fin 4) F} {n₁ n₂ : ℤ}
    (hX : U.complex.X.X i = X) (h₁ : V.complex.X.X j₁ = ⟨F, W₁, n₁⟩)
    (h₂ : V.complex.X.X j₂ = ⟨F, W₂, n₂⟩)
    (hU : U.complex.d i i = 0)
    (a b : F)
    (hg : (eqToHom h₁.symm ≫ V.complex.d j₁ j₂ ≫ eqToHom h₂).val = W₁.saddleMat P a b) :
    (eqToHom (congrArg₂ stackObj hX h₁).symm ≫
      (Placed.stack U V).complex.d (i, j₁) (i, j₂) ≫
      eqToHom (congrArg₂ stackObj hX h₂)).val =
    (U.complex.deg i).negOnePow.val •
      (stackObj X (⟨F, W₁, n₁⟩ : FoamCat P k (Fin 4))).web.saddleMat P (.inr a) (.inr b) := by
  rw [stack_d_eq, hU]
  simp only [stackHom, Pairing.map_zero_left, Functor.map_zero, zero_add, Cx.sgn,
    Mat_.id_apply_self, Units.smul_def]
  change (eqToHom (congrArg₂ stackObj hX h₁).symm ≫
    stackHom ((U.complex.deg i).negOnePow.val • 𝟙 (U.complex.X.X i)) (V.complex.d j₁ j₂) ≫
    eqToHom (congrArg₂ stackObj hX h₂)).val = _
  rw [stackHom_conj_local hX hX h₁ h₂, conj_zsmul_id_local, stackHom_zsmul_left, foam_zsmul_val]
  congr 1
  change (stackObj X (⟨F, W₁, n₁⟩ : FoamCat P k (Fin 4))).web.proj ⬝
    Web.tmul X.web.proj (eqToHom h₁.symm ≫ V.complex.d j₁ j₂ ≫ eqToHom h₂).val = _
  rw [hg]
  ext σ τ
  simp only [Web.proj, Web.saddleMat, Web.tmul, Matrix.diagonal_mul, Matrix.diagonal_apply]
  by_cases hst : σ = τ
  · subst τ
    simp only [ite_true]
    by_cases hA : (stackObj X (⟨F, W₁, n₁⟩ : FoamCat P k (Fin 4))).web.Adm σ
    · have hL : X.web.Adm (σ ∘ Sum.inl) := stackWeb_adm_left hA
      have hR : W₁.Adm (σ ∘ Sum.inr) := stackWeb_adm_right hA
      simp [Web.chi, hA, hL, hR]
    · simp [Web.chi, hA]
  · have hne : σ ∘ Sum.inl ≠ τ ∘ Sum.inl ∨ σ ∘ Sum.inr ≠ τ ∘ Sum.inr := by
      by_contra h
      push Not at h
      exact hst (funext fun | .inl x => congrFun h.1 x | .inr x => congrFun h.2 x)
    rcases hne with h | h <;> simp [hst, h]

private theorem stack_d_zero_of {U V : Diagram P k (Fin 4)}
    {i₁ i₂ : U.complex.X.ι} {j₁ j₂ : V.complex.X.ι}
    (h1 : j₁ = j₂ → U.complex.d i₁ i₂ = 0) (h2 : i₁ = i₂ → V.complex.d j₁ j₂ = 0) :
    (Placed.stack U V).complex.d (i₁, j₁) (i₂, j₂) = 0 := by
  rw [stack_d_eq]
  by_cases hj : j₁ = j₂
  · subst j₂
    by_cases hi : i₁ = i₂
    · subst i₂
      rw [h1 rfl, h2 rfl]
      simp [stackHom, Pairing.map_zero_left, Pairing.map_zero_right]
    · have hsgn : U.complex.sgn i₁ i₂ = 0 := by simp [Cx.sgn, Mat_.id_apply_of_ne _ _ _ hi]
      rw [h1 rfl, hsgn]
      simp [stackHom, Pairing.map_zero_left]
  · have hid : (𝟙 V.complex.X) j₁ j₂ = 0 := Mat_.id_apply_of_ne _ _ _ hj
    by_cases hi : i₁ = i₂
    · subst i₂
      rw [hid, h2 rfl]
      simp [stackHom, Pairing.map_zero_right]
    · have hsgn : U.complex.sgn i₁ i₂ = 0 := by simp [Cx.sgn, Mat_.id_apply_of_ne _ _ _ hi]
      rw [hid, hsgn]
      simp [stackHom, Pairing.map_zero_left, Pairing.map_zero_right]

private theorem pairStack_d_left_val (a b : Fin 3) (pa pb j : Bool) :
    (eqToHom (pairStack_vertex_obj (P := P) (k := k) a b pa pb false j).symm ≫
      (Placed.stack (Placed.crossing a pa) (Placed.crossing b pb)).complex.d
        (pairIdx a b pa pb (false, j)) (pairIdx a b pa pb (true, j)) ≫
      eqToHom (pairStack_vertex_obj a b pa pb true j)).val =
      (pairStackObj a b pa pb false j).web.saddleMat P (.inl a.castSucc) (.inl a.succ) :=
  stack_d_conj_left (U := Placed.crossing a pa) (V := Placed.crossing b pb)
    (crossing_vertex_obj a pa false) (crossing_vertex_obj a pa true)
    (crossing_vertex_obj b pb j) (crossing_d_zero_local b pb j j (by simp))
    a.castSucc a.succ (crossing_d_val_local a pa)

private theorem pairStack_d_right_val (a b : Fin 3) (pa pb i : Bool) :
    (eqToHom (pairStack_vertex_obj (P := P) (k := k) a b pa pb i false).symm ≫
      (Placed.stack (Placed.crossing a pa) (Placed.crossing b pb)).complex.d
        (pairIdx a b pa pb (i, false)) (pairIdx a b pa pb (i, true)) ≫
      eqToHom (pairStack_vertex_obj a b pa pb i true)).val =
      (crossDeg pa i).negOnePow.val •
        (pairStackObj a b pa pb i false).web.saddleMat P (.inr b.castSucc) (.inr b.succ) := by
  rw [← crossing_deg_local (P := P) (k := k) a pa i]
  exact stack_d_conj_right (U := Placed.crossing a pa) (V := Placed.crossing b pb)
    (crossing_vertex_obj a pa i) (crossing_vertex_obj b pb false)
    (crossing_vertex_obj b pb true) (crossing_d_zero_local a pa i i (by simp))
    b.castSucc b.succ (crossing_d_val_local b pb)

private theorem pairStack_d_zero_other (a b : Fin 3) (pa pb : Bool) (u v : Bool × Bool)
    (h1 : ¬(u.1 = false ∧ v.1 = true ∧ u.2 = v.2))
    (h2 : ¬(u.2 = false ∧ v.2 = true ∧ u.1 = v.1)) :
    (Placed.stack (Placed.crossing (P := P) (k := k) a pa)
      (Placed.crossing b pb)).complex.d (pairIdx a b pa pb u) (pairIdx a b pa pb v) = 0 :=
  stack_d_zero_of (U := Placed.crossing a pa) (V := Placed.crossing b pb)
    (fun hj => crossing_d_zero_local a pa u.1 v.1
      (fun ⟨ha, hb⟩ => h1 ⟨ha, hb, (crossingIdx b pb).injective hj⟩))
    (fun hi => crossing_d_zero_local b pb u.2 v.2
      (fun ⟨ha, hb⟩ => h2 ⟨ha, hb, (crossingIdx a pa).injective hi⟩))

private theorem comm_conj {A : Type*} [Category A] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : A}
    (e₁ : Y₁ = Z₁) (e₂ : Y₂ = Z₂) (f : X₁ ⟶ X₂) (g : Z₁ ⟶ Z₂)
    (r₁ : X₁ ⟶ Y₁) (r₂ : X₂ ⟶ Y₂)
    (h : f ≫ r₂ = r₁ ≫ (eqToHom e₁ ≫ g ≫ eqToHom e₂.symm)) :
    f ≫ (r₂ ≫ eqToHom e₂) = (r₁ ≫ eqToHom e₁) ≫ g := by
  subst e₁; subst e₂
  simpa using h

/-- `CubeRecut` from `baseExchangeCx p q` to `crossing 0 p ⋆ crossing 2 q`. -/
def baseTo02 (p q : Bool) :
    MovieTool.CubeRecut (baseExchangeCx (P := P) (k := k) p q)
      (Placed.stack (Placed.crossing 0 p) (Placed.crossing 2 q)).complex where
  vertex := pairIdx 0 2 p q
  term u := baseTo02Recut p q u.1 u.2
  degree := by rintro ⟨(_ | _), (_ | _)⟩ <;> cases p <;> cases q <;> rfl
  edge u v := by
    rcases u with ⟨i₁, j₁⟩
    rcases v with ⟨i₂, j₂⟩
    by_cases h1 : i₁ = false ∧ i₂ = true ∧ j₁ = j₂
    · obtain ⟨rfl, rfl, rfl⟩ := h1
      refine comm_conj (pairStack_vertex_obj 0 2 p q false j₁).symm
        (pairStack_vertex_obj 0 2 p q true j₁).symm _ _ _ _ ?_
      refine webRecut_comm_saddle (baseTo02PairRecut p q false j₁) (baseTo02PairRecut p q true j₁)
        _ _ 0 1 (.inl 0) (.inl 1) ?_ (pairStack_d_left_val 0 2 p q j₁)
        (fun σ _ _ x hx => (hx ⟨x, rfl⟩).elim) ?_ ?_
      · simpa [baseExchangeCx, baseExchangeD] using
          saddle_eqToHom_val (P := P) (k := k) 0 1 (by decide : (0 : Fin 4) ≠ 1)
            (by cases p <;> simp [crossTurn, baseExchangeWeb_surgery0])
            (by cases p <;> cases q <;> cases j₁ <;> simp [crossDeg])
            (baseExchange_saddle0_eq p q j₁)
      · intro σ _; exact ⟨exch02_transport_val p q false j₁ σ (.inl 0),
          exch02_transport_val p q false j₁ σ (.inl 1)⟩
      · intro σ _ h01
        funext x
        rw [exch02_transport_val, exch02_transport_val]
        rcases x with (c | c) <;> fin_cases c <;> simp [h01]
    · by_cases h2 : j₁ = false ∧ j₂ = true ∧ i₁ = i₂
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        refine comm_conj (pairStack_vertex_obj 0 2 p q i₁ false).symm
          (pairStack_vertex_obj 0 2 p q i₁ true).symm _ _ _ _ ?_
        let gScaled := eqToHom (pairStack_vertex_obj (P := P) (k := k) 0 2 p q i₁ false).symm ≫
          (Placed.stack (Placed.crossing 0 p) (Placed.crossing 2 q)).complex.d
            (pairIdx 0 2 p q (i₁, false)) (pairIdx 0 2 p q (i₁, true)) ≫
          eqToHom (pairStack_vertex_obj 0 2 p q i₁ true)
        have hcore : ((baseExchangeObj (P := P) (k := k) p q i₁ false).saddle
            (a := (2 : Fin 4)) (a' := (3 : Fin 4)) (by decide : (2 : Fin 4) ≠ 3) ≫
            eqToHom (baseExchange_saddle2_eq p q i₁)) ≫
              (baseTo02PairRecut p q i₁ true).iso.hom =
            (baseTo02PairRecut p q i₁ false).iso.hom ≫
              ((crossDeg p i₁).negOnePow • gScaled) := by
          refine webRecut_comm_saddle (baseTo02PairRecut p q i₁ false)
            (baseTo02PairRecut p q i₁ true) _ _ 2 3 (.inr 2) (.inr 3) ?_ ?_
            (fun σ _ _ x hx => (hx ⟨x, rfl⟩).elim) ?_ ?_
          · exact saddle_eqToHom_val (P := P) (k := k) 2 3 (by decide : (2 : Fin 4) ≠ 3)
              (by cases q <;> simp [crossTurn, baseExchangeWeb_surgery2])
              (by cases p <;> cases q <;> cases i₁ <;> simp [crossDeg])
              (baseExchange_saddle2_eq p q i₁)
          · rw [Units.smul_def, foam_zsmul_val, pairStack_d_right_val, smul_smul,
              ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _)]
            simp; rfl
          · intro σ _; exact ⟨exch02_transport_val p q i₁ false σ (.inr 2),
              exch02_transport_val p q i₁ false σ (.inr 3)⟩
          · intro σ _ h23
            funext x
            rw [exch02_transport_val, exch02_transport_val]
            rcases x with (c | c) <;> fin_cases c <;> simp [h23]
        have hd2 : (baseExchangeCx (P := P) (k := k) p q).d (i₁, false) (i₁, true) =
            (crossDeg p i₁).negOnePow •
              ((baseExchangeObj p q i₁ false).saddle
                (a := (2 : Fin 4)) (a' := (3 : Fin 4)) (by decide : (2 : Fin 4) ≠ 3) ≫
                eqToHom (baseExchange_saddle2_eq p q i₁)) := by
          simp [baseExchangeCx, baseExchangeD]
        rw [hd2, Units.smul_def, Preadditive.zsmul_comp, hcore, Units.smul_def,
          Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
          ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _)]
        simp only [Units.val_one, one_zsmul, gScaled]
        rfl
      · have hdL : (baseExchangeCx (P := P) (k := k) p q).d (i₁, j₁) (i₂, j₂) = 0 := by
          cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
            simp_all [baseExchangeCx, baseExchangeD]
        rw [hdL]
        erw [pairStack_d_zero_other 0 2 p q (i₁, j₁) (i₂, j₂) h1 h2]
        rw [Limits.zero_comp, Limits.comp_zero]

/-- Signed coordinate isomorphism from `baseExchangeCx p q` to `crossing 2 q ⋆ crossing 0 p`. -/
def baseTo20Iso (p q : Bool) :
    baseExchangeCx (P := P) (k := k) p q ≅
      (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex :=
  Cx.coordinateIso _ _ ((Equiv.prodComm Bool Bool).trans (pairIdx 2 0 q p))
    (fun u => signedIso (crossDeg p u.1 * crossDeg q u.2) (baseTo20Recut p q u.1 u.2).iso)
    (by
      rintro ⟨(_ | _), (_ | _)⟩ <;> cases p <;> cases q <;> rfl)
    (by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases h1 : i₁ = false ∧ i₂ = true ∧ j₁ = j₂
      · obtain ⟨rfl, rfl, rfl⟩ := h1
        have hcore : ((baseExchangeObj (P := P) (k := k) p q false j₁).saddle
            (a := (0 : Fin 4)) (a' := (1 : Fin 4)) (by decide : (0 : Fin 4) ≠ 1) ≫
            eqToHom (baseExchange_saddle0_eq p q j₁)) ≫
              (baseTo20PairRecut p q true j₁).iso.hom =
            (baseTo20PairRecut p q false j₁).iso.hom ≫
              ((crossDeg q j₁).negOnePow •
                (eqToHom (pairStack_vertex_obj 2 0 q p j₁ false).symm ≫
                  (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex.d
                    (pairIdx 2 0 q p (j₁, false)) (pairIdx 2 0 q p (j₁, true)) ≫
                  eqToHom (pairStack_vertex_obj 2 0 q p j₁ true))) := by
          refine webRecut_comm_saddle (baseTo20PairRecut p q false j₁)
            (baseTo20PairRecut p q true j₁) _ _ 0 1 (.inr 0) (.inr 1) ?_ ?_
            (fun σ _ _ x hx => (hx ⟨x, rfl⟩).elim) ?_ ?_
          · exact saddle_eqToHom_val (P := P) (k := k) 0 1 (by decide : (0 : Fin 4) ≠ 1)
              (by cases p <;> simp [crossTurn, baseExchangeWeb_surgery0])
              (by cases p <;> cases q <;> cases j₁ <;> simp [crossDeg])
              (baseExchange_saddle0_eq p q j₁)
          · rw [Units.smul_def, foam_zsmul_val, pairStack_d_right_val, smul_smul,
              ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _)]
            simp; rfl
          · intro σ _; exact ⟨exch20_transport_val p q false j₁ σ (.inr 0),
              exch20_transport_val p q false j₁ σ (.inr 1)⟩
          · intro σ _ h01
            funext x
            rw [exch20_transport_val, exch20_transport_val]
            rcases x with (c | c) <;> fin_cases c <;> simp [h01]
        have hsgn : (crossDeg p true * crossDeg q j₁).negOnePow =
            (crossDeg p false * crossDeg q j₁).negOnePow * (crossDeg q j₁).negOnePow := by
          have hstep : crossDeg p true = crossDeg p false + 1 := by cases p <;> decide
          rw [hstep, add_mul, one_mul, Int.negOnePow_add]
        have hd1 : (baseExchangeCx (P := P) (k := k) p q).d (false, j₁) (true, j₁) =
            (baseExchangeObj p q false j₁).saddle
              (a := (0 : Fin 4)) (a' := (1 : Fin 4)) (by decide : (0 : Fin 4) ≠ 1) ≫
              eqToHom (baseExchange_saddle0_eq p q j₁) := by
          simp [baseExchangeCx, baseExchangeD]
        change (baseExchangeCx p q).d (false, j₁) (true, j₁) ≫
            ((crossDeg p true * crossDeg q j₁).negOnePow •
              ((baseTo20PairRecut p q true j₁).iso.hom ≫
                eqToHom (pairStack_vertex_obj 2 0 q p j₁ true).symm)) =
          ((crossDeg p false * crossDeg q j₁).negOnePow •
              ((baseTo20PairRecut p q false j₁).iso.hom ≫
                eqToHom (pairStack_vertex_obj 2 0 q p j₁ false).symm)) ≫
            (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex.d
              (pairIdx 2 0 q p (j₁, false)) (pairIdx 2 0 q p (j₁, true))
        rw [hd1, Units.smul_def, Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
          ← Category.assoc, hcore, Category.assoc, Units.smul_def, Preadditive.zsmul_comp,
          Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, hsgn,
          mul_assoc, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), mul_one]
        simp [Category.assoc]
      · by_cases h2 : j₁ = false ∧ j₂ = true ∧ i₁ = i₂
        · obtain ⟨rfl, rfl, rfl⟩ := h2
          have hcore : ((baseExchangeObj (P := P) (k := k) p q i₁ false).saddle
              (a := (2 : Fin 4)) (a' := (3 : Fin 4)) (by decide : (2 : Fin 4) ≠ 3) ≫
              eqToHom (baseExchange_saddle2_eq p q i₁)) ≫
                (baseTo20PairRecut p q i₁ true).iso.hom =
              (baseTo20PairRecut p q i₁ false).iso.hom ≫
                (eqToHom (pairStack_vertex_obj 2 0 q p false i₁).symm ≫
                  (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex.d
                    (pairIdx 2 0 q p (false, i₁)) (pairIdx 2 0 q p (true, i₁)) ≫
                  eqToHom (pairStack_vertex_obj 2 0 q p true i₁)) := by
            refine webRecut_comm_saddle (baseTo20PairRecut p q i₁ false)
              (baseTo20PairRecut p q i₁ true) _ _ 2 3 (.inl 2) (.inl 3) ?_
              (pairStack_d_left_val 2 0 q p i₁)
              (fun σ _ _ x hx => (hx ⟨x, rfl⟩).elim) ?_ ?_
            · exact saddle_eqToHom_val (P := P) (k := k) 2 3 (by decide : (2 : Fin 4) ≠ 3)
                (by cases q <;> simp [crossTurn, baseExchangeWeb_surgery2])
                (by cases p <;> cases q <;> cases i₁ <;> simp [crossDeg])
                (baseExchange_saddle2_eq p q i₁)
            · intro σ _; exact ⟨exch20_transport_val p q i₁ false σ (.inl 2),
                exch20_transport_val p q i₁ false σ (.inl 3)⟩
            · intro σ _ h23
              funext x
              rw [exch20_transport_val, exch20_transport_val]
              rcases x with (c | c) <;> fin_cases c <;> simp [h23]
          have hsgn : (crossDeg p i₁).negOnePow * (crossDeg p i₁ * crossDeg q true).negOnePow =
              (crossDeg p i₁ * crossDeg q false).negOnePow := by
            have hstep : crossDeg q true = crossDeg q false + 1 := by cases q <;> decide
            rw [hstep, mul_add, mul_one, Int.negOnePow_add, mul_left_comm, ← Int.negOnePow_add,
              Int.negOnePow_even _ (Even.add_self _), mul_one]
          have hd2 : (baseExchangeCx (P := P) (k := k) p q).d (i₁, false) (i₁, true) =
              (crossDeg p i₁).negOnePow •
                ((baseExchangeObj p q i₁ false).saddle
                  (a := (2 : Fin 4)) (a' := (3 : Fin 4)) (by decide : (2 : Fin 4) ≠ 3) ≫
                  eqToHom (baseExchange_saddle2_eq p q i₁)) := by
            simp [baseExchangeCx, baseExchangeD]
          change (baseExchangeCx p q).d (i₁, false) (i₁, true) ≫
              ((crossDeg p i₁ * crossDeg q true).negOnePow •
                ((baseTo20PairRecut p q i₁ true).iso.hom ≫
                  eqToHom (pairStack_vertex_obj 2 0 q p true i₁).symm)) =
            ((crossDeg p i₁ * crossDeg q false).negOnePow •
                ((baseTo20PairRecut p q i₁ false).iso.hom ≫
                  eqToHom (pairStack_vertex_obj 2 0 q p false i₁).symm)) ≫
              (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex.d
                (pairIdx 2 0 q p (false, i₁)) (pairIdx 2 0 q p (true, i₁))
          rw [hd2, Units.smul_def, Units.smul_def, Units.smul_def, Preadditive.zsmul_comp,
            Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul, ← Units.val_mul, hsgn,
            ← Category.assoc, hcore]
          simp [Category.assoc]
        · have hdL : (baseExchangeCx (P := P) (k := k) p q).d (i₁, j₁) (i₂, j₂) = 0 := by
            cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
              simp_all [baseExchangeCx, baseExchangeD]
          have hdR : (Placed.stack (Placed.crossing (P := P) (k := k) 2 q)
              (Placed.crossing 0 p)).complex.d
              (pairIdx 2 0 q p (j₁, i₁)) (pairIdx 2 0 q p (j₂, i₂)) = 0 :=
            pairStack_d_zero_other 2 0 q p (j₁, i₁) (j₂, i₂)
              (fun ⟨ha, hb, hc⟩ => h2 ⟨ha, hb, hc⟩)
              (fun ⟨ha, hb, hc⟩ => h1 ⟨ha, hb, hc⟩)
          change ((baseExchangeCx (P := P) (k := k) p q).d (i₁, j₁) (i₂, j₂) ≫ _) =
            (_ ≫ (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex.d
              (pairIdx 2 0 q p (j₁, i₁)) (pairIdx 2 0 q p (j₂, i₂)))
          rw [hdL, hdR, Limits.zero_comp, Limits.comp_zero])

/-- Explicit chain isomorphism exchanging adjacent disjoint crossings at sites 0 and 2. -/
def stackExchangeIso (p q : Bool) :
    (Placed.stack (Placed.crossing (P := P) (k := k) 0 p) (Placed.crossing 2 q)).complex ≅
      (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex :=
  (baseTo02 p q).iso.symm ≪≫ baseTo20Iso p q

/-- Exchanging disjoint crossings at sites 0 and 2 evaluates to `+1` on `ThroughTest`
in both directions. -/
theorem stackExchangeIso_entry (p q : Bool) :
    let u := (crossingTest (P := P) (k := k) 0 p).stack (crossingTest 2 q)
    let v := (crossingTest (P := P) (k := k) 2 q).stack (crossingTest 0 p)
    u.entry v (stackExchangeIso p q).hom.f = 1 ∧ v.entry u (stackExchangeIso p q).inv.f = 1 := by
  intro u v
  have hcomp : ∀ (p q : Bool),
      (stackExchangeIso (P := P) (k := k) p q).hom.f
        (pairIdx 0 2 p q (p, q)) (pairIdx 2 0 q p (q, p)) =
      ((baseTo02Recut p q p q).reverse.then (baseTo20Recut p q p q)).iso.hom := by
    intro p q
    change (((baseTo02 (P := P) (k := k) p q).iso.inv.f ≫
      (baseTo20Iso p q).hom.f) (pairIdx 0 2 p q (p, q)) (pairIdx 2 0 q p (q, p))) = _
    rw [Mat_.comp_apply]
    erw [Finset.sum_eq_single (a := (p, q))]
    · have h1 : (baseTo02 (P := P) (k := k) p q).iso.inv.f (pairIdx 0 2 p q (p, q)) (p, q) =
          (baseTo02Recut p q p q).iso.inv := (baseTo02 p q).inverse_vertex (p, q)
      have hdeg0 : crossDeg p p = 0 := by cases p <;> rfl
      have hdeg2 : crossDeg q q = 0 := by cases q <;> rfl
      have h2 : (baseTo20Iso (P := P) (k := k) p q).hom.f (p, q) (pairIdx 2 0 q p (q, p)) =
          (baseTo20Recut p q p q).iso.hom := by
        change MatIndex.coordinateHom (M := (baseExchangeCx (P := P) (k := k) p q).X)
          (N := (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex.X)
          ((Equiv.prodComm Bool Bool).trans (pairIdx 2 0 q p))
          (fun u => signedIso (crossDeg p u.1 * crossDeg q u.2)
            (baseTo20Recut p q u.1 u.2).iso)
          (p, q) (pairIdx 2 0 q p (q, p)) = _
        simp only [MatIndex.coordinateHom, Equiv.trans_apply, eqToHom_refl, Category.comp_id,
          hdeg0, hdeg2, mul_zero, signedIso_zero]
        exact dite_eq_left rfl
      rw [h1, h2]
      rfl
    · intro b _ hb
      have hz : (baseTo02 (P := P) (k := k) p q).iso.inv.f (pairIdx 0 2 p q (p, q)) b = 0 := by
        change (baseTo02 (P := P) (k := k) p q).inverse (pairIdx 0 2 p q (p, q)) b = 0
        simp only [MovieTool.CubeRecut.inverse, baseTo02, dite_eq_right_iff]
        intro h
        exact (hb ((pairIdx 0 2 p q).injective h).symm).elim
      rw [hz, Limits.zero_comp]
    · simp
  have hf : u.entry v (stackExchangeIso p q).hom.f = 1 := by
    dsimp only [u, v]
    cases p <;> cases q
    all_goals
      exact ThroughTest.entry_of_webRecut _ _ _
        ((baseTo02Recut _ _ _ _).reverse.then (baseTo20Recut _ _ _ _)) (hcomp _ _)
  have hb : v.entry u (stackExchangeIso p q).inv.f = 1 := by
    have hprod := (u.entry_equiv v (Cx.HEquiv.ofIso (stackExchangeIso p q))).1
    change u.entry v (stackExchangeIso p q).hom.f *
      v.entry u (stackExchangeIso p q).inv.f = 1 at hprod
    rwa [hf, one_mul] at hprod
  exact ⟨hf, hb⟩

end ExoticS4.Gl2.Tangle.Movie.MM10
