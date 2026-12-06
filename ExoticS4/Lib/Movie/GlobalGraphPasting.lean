/-
Localizing the whole graph track of a product bend or rounding (F l.601–605, 709–713).
-/
module

public import ExoticS4.Lib.Movie.GraphProfileSubdivision
public import ExoticS4.Lib.Movie.LocalGraphPasting

/-! # Finite comparison of both banks in a common framed product -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti Topology
open scoped Manifold ContDiff Topology

variable {E B : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]

local notation "J" => ModelWithCorners.prod I 𝓘(ℝ, ℝ)

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- The two closed banks and their common cut are transported by the same
motion in the product coordinates (F l.601–605, 709–713). -/
def GraphBankTransport {U : TopologicalSpace.Opens (M × ℝ)} (χ : U → X)
    (f g : M → ℝ) (Φ : Diffeotopy (𝓡 4) ∞ X) : Prop :=
  ∀ z : U, ∃ w : U, Φ.final (χ z) = χ w ∧ w.val.1 = z.val.1 ∧
    (g w.val.1 ≤ w.val.2 ↔ f z.val.1 ≤ z.val.2) ∧
    (w.val.2 ≤ g w.val.1 ↔ z.val.2 ≤ f z.val.1)

omit [T2Space M] in
/-- F l.601–605, 709–713: the two pointwise bank tests identify the
actual images of both closed banks in the ambient chart. Fixing the
exterior makes the final map of the chart region onto itself. -/
theorem GraphBankTransport.image_banks {U : TopologicalSpace.Opens (M × ℝ)} {χ : U → X}
    {f g : M → ℝ} {Φ : Diffeotopy (𝓡 4) ∞ X}
    (h : GraphBankTransport χ f g Φ) (hχ : Function.Injective χ)
    (hfix : ∀ x, x ∉ range χ → Φ.final x = x) :
    Φ.final '' (χ '' {z : U | f z.val.1 ≤ z.val.2}) =
      χ '' {z : U | g z.val.1 ≤ z.val.2} ∧
    Φ.final '' (χ '' {z : U | z.val.2 ≤ f z.val.1}) =
      χ '' {z : U | z.val.2 ≤ g z.val.1} := by
  have hinv (z : U) : Φ.final.symm (χ z) ∈ range χ := by
    by_contra hz
    have he : Φ.final.symm (χ z) = χ z :=
      (hfix _ hz).symm.trans (Φ.final.apply_symm_apply (χ z))
    exact hz (he.symm ▸ mem_range_self z)
  have himage (P Q : Set U)
      (hp : ∀ z w : U, Φ.final (χ z) = χ w → (z ∈ P ↔ w ∈ Q)) :
      Φ.final '' (χ '' P) = χ '' Q := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨w, hw, -⟩ := h z
      exact ⟨w, (hp z w hw).mp hz, hw.symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz⟩ := hinv w
      have he := (congrArg Φ.final hz).trans (Φ.final.apply_symm_apply (χ w))
      exact ⟨χ z, ⟨z, (hp z w he).mpr hw, rfl⟩, he⟩
  refine ⟨himage _ _ ?_, himage _ _ ?_⟩
  · intro z w hw
    obtain ⟨v, hv, -, hs, -⟩ := h z
    exact hχ (hv.symm.trans hw) ▸ hs.symm
  · intro z w hw
    obtain ⟨v, hv, -, -, hs⟩ := h z
    exact hχ (hv.symm.trans hw) ▸ hs.symm

private theorem transport_graphProfileStep (F : Filling H X o c)
    (U : TopologicalSpace.Opens (M × ℝ)) (χ : U → X)
    (hχ : IsLocalDiffeomorph J (𝓡 4) ∞ χ) (hopen : IsOpenEmbedding χ)
    (profile : SurfaceData M)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1 ∈ profile.carrier) ∧
      F.surface.f (χ z) = profile.f z.val.1)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ))
    {ι : Type*} (V : ι → Set M) (hV : ∀ i, IsOpen (V i)) {f g : M → ℝ}
    (hstep : GraphProfileStep I V (U : Set (M × ℝ)) f g) :
    ∃ i, ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ χ '' {z : U | z.val.1 ∈ V i} → Φ (t, y) = y) ∧
      GraphBankTransport χ f g Φ ∧ (move F Φ).surface = F.surface ∧
      (∀ i : Fin F.n, (move F Φ).tag i = F.tag i) ∧
      ∀ i : Fin F.n, (move F Φ).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i := by
  obtain ⟨i, A, hA, hAV, hfg, htrack⟩ := hstep.localTrack
  let W : TopologicalSpace.Opens (M × ℝ) := ⟨(U : Set (M × ℝ)) ∩ Prod.fst ⁻¹' V i,
    U.isOpen.inter ((hV i).preimage continuous_fst)⟩
  have hWU : W ≤ U := inter_subset_left
  let incl : W → U := TopologicalSpace.Opens.inclusion hWU
  have hinclOpen : IsOpenEmbedding incl := TopologicalSpace.Opens.isOpenEmbedding_of_le hWU
  have hincl : IsLocalDiffeomorph J J ∞ incl := isLocalDiffeomorph_inclusion hWU
  have hcards : ∀ j, Disjoint (F.chart j '' closedBall (0 : E4) 1) (range (χ ∘ incl)) :=
    fun j => (hballs j).mono_right (range_comp_subset_range incl χ)
  obtain ⟨Φ, hfix, -, hside, -, hsurf, htag, hballs'⟩ :=
    exists_productGraphPasting F W (χ ∘ incl) (fun z => (hincl z).comp (hg := hχ (incl z)))
      (hopen.comp hinclOpen) profile (fun z => hchart (incl z)) f g
      hstep.smoothLeft hstep.smoothRight hA hfg
      (fun t x hx => ⟨htrack t t.property x hx, hAV hx⟩) hcards
  have hrange : range (χ ∘ incl) = χ '' {z : U | z.val.1 ∈ V i} := by
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨incl z, z.property.2, hz⟩,
      fun ⟨z, hz, hzy⟩ => ⟨⟨z.val, z.property, hz⟩, hzy⟩⟩
  refine ⟨i, Φ, fun t y hy => hfix t y (hrange.symm ▸ hy), ?_, hsurf, htag, hballs'⟩
  intro z
  by_cases hz : z.val.1 ∈ V i
  · obtain ⟨w, hw, hb, hs⟩ := hside ⟨z.val, z.property, hz⟩
    exact ⟨incl w, hw, hb, hs⟩
  · have hχz : χ z ∉ range (χ ∘ incl) := fun ⟨v, hv⟩ =>
      hz ((congrArg (fun w : U => w.val.1) (hopen.injective hv)) ▸ v.property.2)
    have heq : f z.val.1 = g z.val.1 := hfg (fun ha => hz (hAV ha))
    exact ⟨z, (Diffeotopy.final_apply Φ _).trans (hfix 1 _ hχz), rfl,
      by simp [heq]⟩

/-- F l.601–605, 709–713: a compact graph change in a common framed
product is a finite sequence of local motions. Every motion carries both
banks and preserves the entire framed sheet, the labels and the chart germs
of the inputs. The cover can be chosen to restrict each supported motion to
its own base patch. -/
theorem exists_finite_graphBankTransport (F : Filling H X o c)
    (U : TopologicalSpace.Opens (M × ℝ)) (χ : U → X)
    (hχ : IsLocalDiffeomorph J (𝓡 4) ∞ χ) (hopen : IsOpenEmbedding χ)
    (profile : SurfaceData M)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1 ∈ profile.carrier) ∧
      F.surface.f (χ z) = profile.f z.val.1)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ))
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    {ι : Type*} (V : ι → Set M) (hV : ∀ i, IsOpen (V i))
    (hcover : ∀ x ∈ K, ∃ i, x ∈ V i)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ U) :
    Relation.ReflTransGen (fun p q => ∃ i, ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ χ '' {z : U | z.val.1 ∈ V i} → Φ (t, y) = y) ∧
      GraphBankTransport χ p q Φ ∧ (move F Φ).surface = F.surface ∧
      (∀ i : Fin F.n, (move F Φ).tag i = F.tag i) ∧
      ∀ i : Fin F.n, (move F Φ).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i) f g :=
  Relation.ReflTransGen.mono
    (fun _ _ h => transport_graphProfileStep F U χ hχ hopen profile hchart hballs V hV h) f g
    (exists_graphProfileSubdivision f g hf hg hK heq V hV hcover htrack)

/-- F l.601–605, 709–713: assemble the product-chart comparisons into one
actual relative motion. It moves the two entire banks in the same direction
and leaves the labelled filling unchanged on its surface and input germs. -/
theorem exists_global_graphPasting (F : Filling H X o c)
    (U : TopologicalSpace.Opens (M × ℝ)) (χ : U → X)
    (hχ : IsLocalDiffeomorph J (𝓡 4) ∞ χ) (hopen : IsOpenEmbedding χ)
    (profile : SurfaceData M)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1 ∈ profile.carrier) ∧
      F.surface.f (χ z) = profile.f z.val.1)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ))
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    {ι : Type*} (V : ι → Set M) (hV : ∀ i, IsOpen (V i))
    (hcover : ∀ x ∈ K, ∃ i, x ∈ V i)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ U) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      GraphBankTransport χ f g Φ ∧ (move F Φ).surface = F.surface ∧
      (∀ i : Fin F.n, (move F Φ).tag i = F.tag i) ∧
      ∀ i : Fin F.n, (move F Φ).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i := by
  have h := exists_finite_graphBankTransport F U χ hχ hopen profile hchart hballs f g hf hg
    hK heq V hV hcover htrack
  clear hg heq htrack
  induction h with
  | refl =>
    exact ⟨Diffeotopy.refl (𝓡 4) ∞ X, fun _ _ _ => Diffeotopy.refl_apply _, fun z => ⟨z, by
      rw [Diffeotopy.final_refl]
      rfl, rfl, Iff.rfl, Iff.rfl⟩,
      by rw [move_refl], move_tag _ _, fun i => Eventually.of_forall fun y => by
        change (Diffeotopy.refl (𝓡 4) ∞ X).final (F.chart i y) = F.chart i y
        rw [Diffeotopy.final_refl]
        rfl⟩
  | tail _ hstep ih =>
    obtain ⟨Φ, hfixΦ, hbankΦ, hsurfΦ, -, hgermΦ⟩ := ih
    obtain ⟨i, Ψ, hfixΨ, hbankΨ, hsurfΨ, -, hgermΨ⟩ := hstep
    refine ⟨Φ.trans Ψ, fun t y hy => ?_, fun z => ?_, ?_, move_tag _ _, fun i => ?_⟩
    · rw [Diffeotopy.trans_apply, hfixΦ t y hy,
        hfixΨ t y (fun h => hy (image_subset_range _ _ h))]
    · obtain ⟨u, hu, hbu, hposu, hnegu⟩ := hbankΦ z
      obtain ⟨v, hv, hbv, hposv, hnegv⟩ := hbankΨ u
      refine ⟨v, ?_, hbv.trans hbu, hposv.trans hposu, hnegv.trans hnegu⟩
      rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply, hu, hv]
    · rw [← move_move]
      change (move F Φ).surface.map Ψ.final.toEquiv = F.surface
      rw [hsurfΦ]
      exact hsurfΨ
    · exact ((hgermΦ i).and (hgermΨ i)).mono fun y hy => by
        change (Φ.trans Ψ).final (F.chart i y) = F.chart i y
        rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply]
        exact (congrArg Ψ.final hy.1).trans hy.2

end ExoticS4.Movie
