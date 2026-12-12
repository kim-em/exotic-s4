module

public import ExoticS4.Lib.Annular.SimultaneousPolarExterior

/-!
# Whole-complement attachments inside disjoint doubled input collars

F 319–324, 388–398. A shell translation must act on the entire complement:
one strand can enter several polar collars and leave them through the ordinary
part. A second cutoff in the negative doubled radius makes the radial
diffeomorphism compactly supported on both sides. Conjugation in the disjoint
collars then glues smoothly to the identity on the ambient manifold.
-/

@[expose] public noncomputable section

open Set Function Filter Manifold Metric TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.WholeCollarAttachment

open BlownUpShell

section Radius

variable {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b)

/-- A radial shell translation which fixes the far negative end of a doubled
collar as well as the positive outer boundary. -/
def radius := (productRadius hd hcb).trans
  (productRadius (a := a) (d := d) hd (c := d - 2) (b := d - 1) (by linarith)).symm

include hac in
private theorem radius_eq (r : ℝ) (hr : a ≤ r) :
    radius hd hcb r = productRadius hd hcb r := by
  let low := productRadius (a := a) (d := d) hd (c := d - 2) (b := d - 1) (by linarith)
  have wall : productRadius hd hcb a = d := by rw [productRadius_inner hd hcb hac.le]; ring
  have mono : Monotone (productRadius hd hcb) := by
    intro x y h
    simpa only [productRadius, radiusDiffeomorph_apply] using
      (strictMono_moveRadius (a := c) (d := c - (a - d)) (by linarith) hcb).monotone h
  have le : d ≤ productRadius hd hcb r := wall.ge.trans (mono hr)
  change low.symm _ = _
  apply low.symm_apply_eq.mpr
  exact (productRadius_outer hd (show d - 2 < d - 1 by linarith)
    (show d - 1 ≤ productRadius hd hcb r by linarith)).symm

include hac in
private theorem radius_fixed (r : ℝ) (hr : r ∉ Icc (d - 2) b) : radius hd hcb r = r := by
  let low := productRadius (a := a) (d := d) hd (c := d - 2) (b := d - 1) (by linarith)
  change low.symm _ = r
  apply low.symm_apply_eq.mpr
  change productRadius hd hcb r = low r
  by_cases h : r ≤ d - 2
  · rw [productRadius_inner hd hcb (by linarith), show low r = r - (a - d) from
      productRadius_inner hd _ h]
  · have hb : b ≤ r := le_of_not_ge fun h' ↦ hr ⟨le_of_not_ge h, h'⟩
    rw [productRadius_outer hd hcb hb]
    exact (productRadius_outer hd _ (by linarith)).symm

end Radius

section Glue

variable {V H Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  [TopologicalSpace Z] [ChartedSpace H Z] {J : ModelWithCorners ℝ V H}
  {n : ℕ} (U : Fin n → TopologicalSpace.Opens Z)
  (sep : Pairwise fun i j ↦ Disjoint (U i : Set Z) (U j))
  (φ : ∀ i, U i ≃ₘ⟮J, J⟯ U i)

/-- Apply the unique collar map at a point covered by disjoint collars. -/
def glue (x : Z) : Z := by
  classical
  exact if h : ∃ i, x ∈ U i then (φ h.choose ⟨x, h.choose_spec⟩).val else x

include sep in
private theorem glue_on (i : Fin n) (x : U i) : glue U φ x.val = (φ i x).val := by
  classical
  have hx : ∃ j, x.val ∈ U j := ⟨i, x.property⟩
  have hi : hx.choose = i := by
    by_contra ne
    exact (sep ne).notMem_of_mem_left hx.choose_spec x.property
  simp only [glue, dite_eq_left hx]
  exact (show ∀ j (hj : x.val ∈ U j), j = i → (φ j ⟨x.val, hj⟩).val = (φ i x).val from
    fun j hj he ↦ by subst j; rfl) _ _ hi

private theorem glue_off (x : Z) (h : ∀ i, x ∉ U i) : glue U φ x = x := by
  classical
  simp [glue, not_exists.mpr h]

include sep in
private theorem glue_smooth {C : Fin n → Set Z} (closed : ∀ i, IsClosed (C i))
    (sub : ∀ i, C i ⊆ U i) (fixed : ∀ i (x : U i), x.val ∉ C i → φ i x = x) :
    ContMDiff J J ∞ (glue U φ) := by
  classical
  intro x
  by_cases h : ∃ i, x ∈ U i
  · obtain ⟨i, hx⟩ := h
    apply (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U i))).mp
    have eqn : (fun z : U i ↦ glue U φ z.val) = fun z ↦ (φ i z).val :=
      funext (glue_on U sep φ i)
    rw [eqn]
    exact (contMDiff_subtypeVal.comp (φ i).contMDiff).contMDiffAt
  · by_cases hc : x ∈ ⋃ i, C i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hc
      exact False.elim (h ⟨i, sub i hi⟩)
    · have he : glue U φ =ᶠ[𝓝 x] id := by
        filter_upwards [(isClosed_iUnion_of_finite closed).isOpen_compl.mem_nhds hc] with y hy
        by_cases hit : ∃ i, y ∈ U i
        · obtain ⟨i, hi⟩ := hit
          exact (glue_on U sep φ i ⟨y, hi⟩).trans
            (congrArg Subtype.val (fixed i ⟨y, hi⟩ (fun h ↦ hy (mem_iUnion.mpr ⟨i, h⟩))))
        · exact glue_off U φ y (not_exists.mp hit)
      exact contMDiffAt_id.congr_of_eventuallyEq he

include sep in
private theorem glue_inverse (x : Z) :
    glue U (fun i ↦ (φ i).symm) (glue U φ x) = x := by
  classical
  by_cases h : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := h
    let z : U i := ⟨x, hi⟩
    rw [glue_on U sep φ i z, glue_on U sep (fun j ↦ (φ j).symm) i (φ i z)]
    simp [z]
  · rw [glue_off U φ x (not_exists.mp h), glue_off U _ x (not_exists.mp h)]

/-- Extend all collar diffeomorphisms by identity simultaneously. Closed
supports in the ambient space make the resulting diffeomorphism smooth
across every interface with the ordinary part of the complement. -/
def glueDiffeomorph {C : Fin n → Set Z} (closed : ∀ i, IsClosed (C i))
    (sub : ∀ i, C i ⊆ U i) (fixed : ∀ i (x : U i), x.val ∉ C i → φ i x = x) : Z ≃ₘ⟮J, J⟯ Z where
  toFun := glue U φ
  invFun := glue U (fun i ↦ (φ i).symm)
  left_inv := by exact glue_inverse U sep φ
  right_inv := by exact glue_inverse U sep (fun i ↦ (φ i).symm)
  contMDiff_toFun := by exact glue_smooth U sep φ closed sub fixed
  contMDiff_invFun := by exact glue_smooth U sep _ closed sub (fun i x hx ↦
    (φ i).injective (((φ i).apply_symm_apply x).trans (fixed i x hx).symm))

end Glue

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : E) 1
local notation "Y" => ℝ × S
local notation "JY" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩

variable {V H Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z] {J : ModelWithCorners ℝ V H}
  {n : ℕ} (U : Fin n → TopologicalSpace.Opens Z)
  (sep : Pairwise fun i j ↦ Disjoint (U i : Set Z) (U j))
  (collar : ∀ i, Y ≃ₘ⟮JY, J⟯ U i)
  {a c b d : Fin n → ℝ} (hd : ∀ i, d i ≤ a i) (hac : ∀ i, a i < c i) (hcb : ∀ i, c i < b i)

/-- The radial map in the specified doubled collar coordinates. -/
def shell (i : Fin n) : U i ≃ₘ⟮J, J⟯ U i :=
  (((collar i).symm.trans (Diffeomorph.prodCongr (radius (hd i) (hcb i))
    (Diffeomorph.refl (𝓡 2) S ∞))).trans (collar i))

/-- Closed radial box carrying the shell motion in the ambient manifold. -/
def shellSupport (i : Fin n) : Set Z :=
  (fun y : Y ↦ ((collar i y).val : Z)) '' (Icc (d i - 2) (b i) ×ˢ univ)

/-- F 388–398. The smooth shell comparison of a whole ambient complement
with labelled disjoint doubled collars. Each input can shrink independently,
including to zero. -/
def attachment : Z ≃ₘ⟮J, J⟯ Z := by
 exact glueDiffeomorph U sep (shell U collar hd hcb)
  (C := shellSupport U collar (b := b) (d := d))
  (fun i ↦ ((isCompact_Icc.prod (isCompact_univ (X := S))).image
    (continuous_subtypeVal.comp (collar i).continuous)).isClosed)
  (fun i _ ⟨y, _, he⟩ ↦ he ▸ (collar i y).property)
  (fun i x hx ↦ by
    have hr : ((collar i).symm x).1 ∉ Icc (d i - 2) (b i) := fun hr ↦ hx
      ⟨(collar i).symm x, ⟨hr, mem_univ _⟩, congrArg Subtype.val ((collar i).apply_symm_apply x)⟩
    change collar i (radius (hd i) (hcb i) ((collar i).symm x).1, ((collar i).symm x).2) = x
    rw [radius_fixed (hd i) (hac i) (hcb i) _ hr]
    exact (collar i).apply_symm_apply x)


local notation "φ" => attachment U sep collar hd hac hcb

/-- On each input chart the ambient map is exactly its radial translation,
with unchanged angular coordinate. This holds on the full doubled chart. -/
theorem attachment_collar (i : Fin n) (y : Y) :
    φ (collar i y).val = (collar i (radius (hd i) (hcb i) y.1, y.2)).val := by
  exact (glue_on U sep _ i (collar i y)).trans (by simp [shell, Prod.map])

/-- Both the map and its derivative equal the identity locally off the
finite union of compact shell boxes. -/
theorem attachment_off_support {x : Z}
    (out : x ∉ ⋃ i, shellSupport U collar (b := b) (d := d) i) : ⇑φ =ᶠ[𝓝 x] id := by
  let C := shellSupport U collar (b := b) (d := d)
  have closed (i : Fin n) : IsClosed (C i) := ((isCompact_Icc.prod
    (isCompact_univ (X := S))).image (continuous_subtypeVal.comp (collar i).continuous)).isClosed
  filter_upwards [(isClosed_iUnion_of_finite closed).isOpen_compl.mem_nhds out] with z hz
  by_cases h : ∃ i, z ∈ U i
  · obtain ⟨i, hi⟩ := h
    let y := (collar i).symm ⟨z, hi⟩
    have hy : (collar i y).val = z := congrArg Subtype.val ((collar i).apply_symm_apply ⟨z, hi⟩)
    have hr : y.1 ∉ Icc (d i - 2) (b i) := fun h ↦ hz (mem_iUnion.mpr
      ⟨i, y, ⟨h, mem_univ _⟩, hy⟩)
    exact hy ▸ (show φ (collar i y).val = (collar i y).val by
      rw [attachment_collar, radius_fixed (hd i) (hac i) (hcb i) _ hr])
  · exact glue_off U _ z (not_exists.mp h)

/-- A protected boundary face has stationary germs in the whole complement. -/
theorem attachment_off {x : Z} (hx : ∀ i, x ∉ U i) : ⇑φ =ᶠ[𝓝 x] id := by
  apply attachment_off_support
  intro h
  obtain ⟨i, y, _, he⟩ := mem_iUnion.mp h
  exact hx i (he ▸ (collar i y).property)

/-- A change of whole-complement presentation commuting with the labelled
radial coordinates up to a fixed angular change on each compact doubled
shell box commutes with attachment on every point of the complement. -/
theorem attachment_natural {Z' : Type*} [TopologicalSpace Z'] [T2Space Z'] [ChartedSpace H Z']
    (U' : Fin n → TopologicalSpace.Opens Z')
    (sep' : Pairwise fun i j ↦ Disjoint (U' i : Set Z') (U' j))
    (collar' : ∀ i, Y ≃ₘ⟮JY, J⟯ U' i) (e : Z ≃ₘ⟮J, J⟯ Z')
    (g : Fin n → S ≃ S)
    (eqn : ∀ i r, r ∈ Icc (d i - 2) (b i) → ∀ u : S,
      e (collar i (r, u)).val = (collar' i (r, g i u)).val)
    (x : Z) :
    e (φ x) = attachment U' sep' collar' hd hac hcb (e x) := by
  classical
  by_cases hit : x ∈ ⋃ i, shellSupport U collar (b := b) (d := d) i
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hit
    let ρ := radius (hd i) (hcb i)
    have hr : ρ y.1 ∈ Icc (d i - 2) (b i) := by
      by_contra out
      have back : ρ (ρ y.1) = ρ y.1 := radius_fixed (hd i) (hac i) (hcb i) _ out
      exact out ((ρ.injective back).symm ▸ hy.1)
    rw [attachment_collar, eqn i y.1 hy.1 y.2, attachment_collar, eqn i _ hr]
  · have out : e x ∉ ⋃ i, shellSupport U' collar' (b := b) (d := d) i := by
      intro h
      obtain ⟨i, y, hy, he⟩ := mem_iUnion.mp h
      have eq := eqn i y.1 hy.1 ((g i).symm y.2)
      rw [(g i).apply_symm_apply] at eq
      exact hit (mem_iUnion.mpr ⟨i, (y.1, (g i).symm y.2), ⟨hy.1, mem_univ _⟩,
        e.injective (eq.trans he)⟩)
    exact (congrArg e ((attachment_off_support U sep collar hd hac hcb hit).eq_of_nhds)).trans
      ((attachment_off_support U' sep' collar' hd hac hcb out).eq_of_nhds).symm

/-- Compatibility on the compact doubled shell boxes transports the complete
tangent representatives as well as the underlying tangle. -/
theorem tangent_natural {Z' : Type*} [TopologicalSpace Z'] [T2Space Z'] [ChartedSpace H Z']
    (U' : Fin n → TopologicalSpace.Opens Z')
    (sep' : Pairwise fun i j ↦ Disjoint (U' i : Set Z') (U' j))
    (collar' : ∀ i, Y ≃ₘ⟮JY, J⟯ U' i) (e : Z ≃ₘ⟮J, J⟯ Z') (g : Fin n → S ≃ S)
    (eqn : ∀ i r, r ∈ Icc (d i - 2) (b i) → ∀ u : S,
      e (collar i (r, u)).val = (collar' i (r, g i u)).val)
    (v : TangentBundle J Z) :
    tangentMap J J e (tangentMap J J φ v) =
      tangentMap J J (attachment U' sep' collar' hd hac hcb) (tangentMap J J e v) := by
  let ψ := attachment U' sep' collar' hd hac hcb
  have comm : e ∘ φ = ψ ∘ e := funext
    (attachment_natural U sep collar hd hac hcb U' sep' collar' e g eqn)
  exact ((tangentMap_comp_at (f := φ) (g := e) v (e.mdifferentiable (by simp) _)
    ((φ).mdifferentiable (by simp) _)).symm.trans
    (congrArg (fun f ↦ tangentMap J J f v) comm)).trans
      (tangentMap_comp_at (f := e) (g := ψ) v (ψ.mdifferentiable (by simp) _)
        (e.mdifferentiable (by simp) _))

/-- The retained part of a fixed physical region after imposing every input
wall; points outside all collar charts are included without an input test. -/
def retained (R : Set Z) (r : Fin n → ℝ) : Set Z :=
  R \ ⋃ i, (fun y : Y ↦ (collar i y).val) '' {y | y.1 < r i}

/-- Along with the fixed boundary faces, include exactly the chosen radial
wall of each input collar. -/
def banks (K : Set Z) (r : Fin n → ℝ) : Set Z :=
  K ∪ ⋃ i, (fun y : Y ↦ (collar i y).val) '' {y | y.1 = r i}

include hac in
private theorem radius_tests (i : Fin n) (r : ℝ) :
    (d i ≤ radius (hd i) (hcb i) r ↔ a i ≤ r) ∧
    (radius (hd i) (hcb i) r = d i ↔ r = a i) := by
  have ha : radius (hd i) (hcb i) (a i) = d i := by
    rw [radius_eq (hd i) (hac i) (hcb i) _ le_rfl, productRadius_inner _ _ (hac i).le]; ring
  have mono (a c b d : ℝ) (h₁ : d ≤ a) (h₂ : c < b) : StrictMono (productRadius h₁ h₂) := by
    intro x y h
    simpa only [productRadius, radiusDiffeomorph_apply] using
      strictMono_moveRadius (a := c) (d := c - (a - d)) (by linarith) h₂ h
  let low := productRadius (hd i) (show d i - 2 < d i - 1 by linarith)
  have ml : StrictMono low := mono _ _ _ _ (hd i) _
  have ml' : StrictMono low.symm := fun x y h ↦ ml.lt_iff_lt.mp (by simpa using h)
  have m : StrictMono (radius (hd i) (hcb i)) := ml'.comp (mono _ _ _ _ (hd i) (hcb i))
  exact ⟨(congrArg (fun x ↦ x ≤ radius (hd i) (hcb i) r) ha).symm.to_iff.trans m.le_iff_le,
    (congrArg (fun x ↦ radius (hd i) (hcb i) r = x) ha).symm.to_iff.trans m.injective.eq_iff⟩

private theorem fixed_outside_shells (x : Z) (R : Set Z) (hx : x ∈ retained U collar R a)
    (off : ∀ i (y : Y), y.1 ∈ Icc (a i) (b i) → (collar i y).val ≠ x) : φ x = x := by
  classical
  by_cases hit : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hit
    let y := (collar i).symm ⟨x, hi⟩
    have eqn : (collar i y).val = x := congrArg Subtype.val ((collar i).apply_symm_apply ⟨x, hi⟩)
    have lower : a i ≤ y.1 := le_of_not_gt fun h ↦ hx.2 (mem_iUnion.mpr ⟨i, y, h, eqn⟩)
    have upper : b i ≤ y.1 := le_of_not_ge fun h ↦ off i y ⟨lower, h⟩ eqn
    exact (congrArg φ eqn).symm.trans ((attachment_collar U sep collar hd hac hcb i y).trans (by
      rw [radius_eq (hd i) (hac i) (hcb i) _ lower, productRadius_outer _ _ upper]
      exact eqn))
  · exact (attachment_off U sep collar hd hac hcb (not_exists.mp hit)).eq_of_nhds

/-- F 388–393, 397–398. For a common retained point it is enough for two
presentations to agree on the *finite physical shells*. Their negative doubles,
outer collars and ordinary charts may be chosen independently. This is the
overlap identity after selecting shells within straightened product germs. -/
theorem attachment_natural_on_shells {Z' : Type*} [TopologicalSpace Z'] [T2Space Z']
    [ChartedSpace H Z'] (U' : Fin n → TopologicalSpace.Opens Z')
    (sep' : Pairwise fun i j ↦ Disjoint (U' i : Set Z') (U' j))
    (collar' : ∀ i, Y ≃ₘ⟮JY, J⟯ U' i) (e : Z ≃ₘ⟮J, J⟯ Z') (g : Fin n → S ≃ S)
    (eqn : ∀ i r, r ∈ Icc (d i) (b i) → ∀ u : S,
      e (collar i (r, u)).val = (collar' i (r, g i u)).val)
    (R : Set Z) (R' : Set Z') (x : Z) (hx : x ∈ retained U collar R a)
    (he : e x ∈ retained U' collar' R' a) :
    e (φ x) = attachment U' sep' collar' hd hac hcb (e x) := by
  classical
  by_cases hit : ∃ (i : Fin n) (y : Y), y.1 ∈ Icc (a i) (b i) ∧ (collar i y).val = x
  · obtain ⟨i, y, hy, rfl⟩ := hit
    let ρ := radius (hd i) (hcb i)
    have wall : d i ≤ ρ y.1 := (radius_tests hd hac hcb i _).1.mpr hy.1
    have upper : ρ y.1 ≤ b i := by
      have mono : StrictMono (productRadius (hd i) (hcb i)) := by
        intro u v huv
        simpa only [productRadius, radiusDiffeomorph_apply] using
          strictMono_moveRadius (a := c i) (d := c i - (a i - d i)) (by linarith [hd i])
            (hcb i) huv
      exact (radius_eq (hd i) (hac i) (hcb i) _ hy.1).le.trans
        ((mono.monotone hy.2).trans (productRadius_outer (hd i) (hcb i) le_rfl).le)
    rw [attachment_collar, eqn i y.1 ⟨(hd i).trans hy.1, hy.2⟩ y.2, attachment_collar,
      eqn i _ ⟨wall, upper⟩]
  · have off (i : Fin n) (y : Y) (hy : y.1 ∈ Icc (a i) (b i)) :
        (collar i y).val ≠ x := fun h ↦ hit ⟨i, y, hy, h⟩
    have off' (i : Fin n) (y : Y) (hy : y.1 ∈ Icc (a i) (b i)) :
        (collar' i y).val ≠ e x := by
      intro h
      have eq := eqn i y.1 ⟨(hd i).trans hy.1, hy.2⟩ ((g i).symm y.2)
      rw [(g i).apply_symm_apply] at eq
      exact off i (y.1, (g i).symm y.2) hy (e.injective (eq.trans h))
    exact (congrArg e (fixed_outside_shells U sep collar hd hac hcb x R hx off)).trans
      (fixed_outside_shells U' sep' collar' hd hac hcb _ R' he off').symm

private theorem chart_test (i : Fin n) (P Q : ℝ → Prop)
    (ok : ∀ r, Q (radius (hd i) (hcb i) r) ↔ P r) (x : Z) :
    φ x ∈ (fun y : Y ↦ (collar i y).val) '' {y | Q y.1} ↔
      x ∈ (fun y : Y ↦ (collar i y).val) '' {y | P y.1} := by
  constructor
  · rintro ⟨y, hy, hx⟩
    let ρ := radius (hd i) (hcb i)
    let v : Y := (ρ.symm y.1, y.2)
    have hv : (ρ v.1, v.2) = y := Prod.ext (ρ.apply_symm_apply _) rfl
    exact ⟨v, (ok _).mp (show Q (ρ v.1) from (congrArg Q (congrArg Prod.fst hv)).mpr hy),
      (φ).injective ((attachment_collar U sep collar hd hac hcb i v).trans
        ((congrArg (fun z : Y ↦ (collar i z).val) hv).trans hx))⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (ok _).mpr hy, (attachment_collar U sep collar hd hac hcb i y).symm⟩

private theorem fixed_set (L : Set Z) (outside : ∀ i, Disjoint (U i : Set Z) L) (x : Z) :
    φ x ∈ L ↔ x ∈ L := by
  have fix (z : Z) (hz : z ∈ L) : φ z = z := (attachment_off U sep collar hd hac hcb
    (fun i ↦ (outside i).symm.notMem_of_mem_left hz)).eq_of_nhds
  exact ⟨fun hx ↦ ((φ).injective (fix _ hx)) ▸ hx, fun hx ↦ (fix _ hx).symm ▸ hx⟩

/-- The glued map preserves the full retained region, carrying all positive
inner walls to the selected final walls and fixing the outer region. -/
theorem retained_iff (R : Set Z) (inside : ∀ i, (U i : Set Z) ⊆ R) (x : Z) :
    φ x ∈ retained U collar R d ↔ x ∈ retained U collar R a := by
  have region := not_iff_not.mp (fixed_set U sep collar hd hac hcb Rᶜ
    (fun i ↦ disjoint_compl_right_iff_subset.mpr (inside i)) x)
  refine and_congr region (not_congr ?_)
  simp only [mem_iUnion]
  exact exists_congr fun i ↦ chart_test U sep collar hd hac hcb i (· < a i) (· < d i)
    (fun r ↦ lt_iff_not_ge.trans
      ((not_congr (radius_tests hd hac hcb i r).1).trans lt_iff_not_ge.symm)) x

/-- Fixed boundary faces and all the input boundary spheres satisfy the
boundary condition before and after shell attachment. -/
theorem banks_iff (K : Set Z) (clear : ∀ i, Disjoint (U i : Set Z) K) (x : Z) :
    φ x ∈ banks U collar K d ↔ x ∈ banks U collar K a := by
  refine or_congr (fixed_set U sep collar hd hac hcb K clear x) ?_
  simp only [mem_iUnion]
  exact exists_congr fun i ↦ chart_test U sep collar hd hac hcb i (· = a i) (· = d i)
    (fun r ↦ (radius_tests hd hac hcb i r).2) x

variable [FiniteDimensional ℝ V] [IsManifold J ∞ Z]

/-- Include a doubled collar smoothly in the ambient complement. -/
def inclusion (i : Fin n) : C^∞⟮JY, Y; J, Z⟯ :=
  ⟨fun y ↦ (collar i y).val, contMDiff_subtypeVal.comp (collar i).contMDiff⟩

/-- The marking of an input is determined by its own collar inclusion. -/
def inputMark (i : Fin n) (u : S) (v : Fin 2 → TangentSpace (𝓡 2) u) (r : ℝ) :
    TargetCollars J Z Unit :=
  let k := inclusion U collar i
  let m := polarMarkings (fun _ : Unit ↦ u) (fun _ ↦ v) r
  { ray := fun j ↦ k.comp (m.ray j)
    frame := fun j l ↦ ContMDiffMap.comp
      (⟨tangentMap JY J k, k.contMDiff.contMDiff_tangentMap (by simp)⟩ :
      C^∞⟮(JY).tangent, TangentBundle JY Y; J.tangent, TangentBundle J Z⟯) (m.frame j l)
    frame_base := fun j l t ↦ congrArg k (m.frame_base j l t) }

omit [FiniteDimensional ℝ V] in
private theorem carries_input (i : Fin n) (u : S) (v : Fin 2 → TangentSpace (𝓡 2) u) :
    CarriesCollars φ (inputMark U collar i u v (a i)) (inputMark U collar i u v (d i)) := by
  let k := inclusion U collar i
  let ψ := Diffeomorph.prodCongr (radius (hd i) (hcb i)) (Diffeomorph.refl (𝓡 2) S ∞)
  let m (r : ℝ) := polarMarkings (fun _ : Unit ↦ u) (fun _ ↦ v) r
  have eqn : φ ∘ k = k ∘ ψ := funext (attachment_collar U sep collar hd hac hcb i)
  rintro ⟨⟩
  have ht := (continuous_subtypeVal.tendsto (0 : unitInterval)).eventually
    (productRadius_ray (hd i) (hac i) (hcb i))
  filter_upwards [ht] with t h
  have wall : radius (hd i) (hcb i) (a i + t) = d i + t :=
    (radius_eq (hd i) (hac i) (hcb i) _ (le_add_of_nonneg_right t.property.1)).trans h
  have ray : ψ ((m (a i)).ray () t) = (m (d i)).ray () t := Prod.ext wall rfl
  refine ⟨(congrFun eqn _).trans (congrArg k ray), fun j ↦ ?_⟩
  let Vj : TangentBundle (𝓡 2) S := ⟨u, v j⟩
  have angle : ψ ∘ (fun s : S ↦ (a i + (t : ℝ), s)) = fun s ↦ (d i + (t : ℝ), s) :=
    funext fun _ ↦ Prod.ext wall rfl
  have ang := tangentMap_comp_at (f := fun s : S ↦ (a i + (t : ℝ), s)) (g := ψ) Vj
    (ψ.mdifferentiable (by simp) _) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [angle] at ang
  simp only [tangentMap_prod_right] at ang
  have vector : tangentMap JY JY ψ ((m (a i)).frame () j t) = (m (d i)).frame () j t := ang.symm
  let w := (m (a i)).frame () j t
  exact ((tangentMap_comp_at (f := k) (g := φ) w ((φ).mdifferentiable (by simp) _)
    k.mdifferentiableAt).symm.trans (congrArg (fun g ↦ tangentMap JY J g w) eqn)).trans
    ((tangentMap_comp_at (f := ψ) (g := k) w k.mdifferentiableAt (ψ.mdifferentiable (by simp) _)
      ).trans (congrArg (tangentMap JY J k) vector))

/-- A port on the physical complement or on one of its labelled input spheres. -/
inductive Port (U : Fin n → TopologicalSpace.Opens Z) (J : ModelWithCorners ℝ V H)
    [IsManifold J ∞ Z]
  /-- A boundary marking outside every input chart. -/
  | fixed (m : TargetCollars J Z Unit) (out : ∀ᶠ t in 𝓝 0, ∀ i, m.ray () t ∉ U i)
  /-- One labelled direction and its two angular vectors. -/
  | input (i : Fin n) (u : S) (v : Fin 2 → TangentSpace (𝓡 2) u)

/-- The geometric marking of an end at a prescribed tuple of wall radii. -/
def Port.mark (q : Port U J) (r : Fin n → ℝ) : TargetCollars J Z Unit :=
  match q with
  | .fixed m _ => m
  | .input i u v => inputMark U collar i u v (r i)

omit [FiniteDimensional ℝ V] in
/-- All input and physical markings transport with their normal representatives. -/
theorem Port.carries (q : Port U J) : CarriesCollars φ (q.mark U collar a) (q.mark U collar d) := by
  cases q with
  | input i u v => exact carries_input U sep collar hd hac hcb i u v
  | fixed m out =>
    rintro ⟨⟩
    filter_upwards [out] with t ht
    have he := attachment_off U sep collar hd hac hcb ht
    refine ⟨he.eq_of_nhds, fun j ↦ ?_⟩
    let z := m.frame () j t
    have hz : ⇑φ =ᶠ[𝓝 z.proj] id := (m.frame_base () j t) ▸ he
    obtain ⟨O, hO, ho, hmem⟩ := mem_nhds_iff.mp hz
    have uniq := ho.uniqueMDiffOn (I := J) _ hmem
    calc tangentMap J J φ z = tangentMapWithin J J φ O z :=
           (tangentMapWithin_eq_tangentMap uniq ((φ).mdifferentiable (by simp) _)).symm
         _ = tangentMapWithin J J id O z := tangentMapWithin_congr (fun _ hx ↦ hO hx) z hmem
         _ = tangentMap J J id z := tangentMapWithin_eq_tangentMap uniq mdifferentiableAt_id
         _ = z := congrFun (tangentMap_id (I := J)) z

variable {ι : Type*} (ports : ι → Port U J)

/-- Evaluate every prescribed collar in the same whole complement. -/
def markings (r : Fin n → ℝ) : TargetCollars J Z ι where
  ray j := ((ports j).mark U collar r).ray ()
  frame j := ((ports j).mark U collar r).frame ()
  frame_base j := ((ports j).mark U collar r).frame_base ()

variable {L M : Type*} [TopologicalSpace L] {I : ModelWithCorners ℝ ℝ L}
  [TopologicalSpace M] [ChartedSpace L M] [IsManifold I ∞ M] (source : SourceCollars I M ι)
  (R K : Set Z) (inside : ∀ i, (U i : Set Z) ⊆ R) (clear : ∀ i, Disjoint (U i : Set Z) K)

/-- F 388–398. Attach all labelled shells, including through radius zero,
to the entire parametrized framed tangle, with its boundary faces fixed. -/
def parametrized :
    FramedExterior source (markings U collar ports a)
      (retained U collar R a) (banks U collar K a) ≃ₜ
    FramedExterior source (markings U collar ports d)
      (retained U collar R d) (banks U collar K d) :=
  framedExteriorHomeomorph φ (fun j ↦ (ports j).carries U sep collar hd hac hcb ())
    (retained_iff U sep collar hd hac hcb R inside) (banks_iff U sep collar hd hac hcb K clear)

/-- F 388–398. The whole-complement shell map on geometric framed tangles,
with the quotient topology and arbitrary incidence with the input collars. -/
def geometric :
    GeometricFramedExterior source (markings U collar ports a)
      (retained U collar R a) (banks U collar K a) ≃ₜ
    GeometricFramedExterior source (markings U collar ports d)
      (retained U collar R d) (banks U collar K d) :=
  geometricExteriorHomeomorph φ (fun j ↦ (ports j).carries U sep collar hd hac hcb ())
    (retained_iff U sep collar hd hac hcb R inside) (banks_iff U sep collar hd hac hcb K clear)

end ExoticS4.Annular.WholeCollarAttachment
