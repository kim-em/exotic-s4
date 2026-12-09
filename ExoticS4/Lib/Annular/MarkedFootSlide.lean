module

public import ExoticS4.Lib.Annular.RadialSpectator
public import ExoticS4.Lib.Gl2.Tangle.MorseGeneration

/-!
# Moving the subdivision through a marked product foot

In the routed web model of F 817–825 and 1539–1545, mark the two pieces
adjacent to the foot. The open evaluation removes the subdivision on the incoming
piece and inserts it on the outgoing piece. After closing, the same product
ribbon interchanges the names of the two adjacent pieces. This gives two
independently specified matrices to compare with the marked counit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory Gl2 Gl2.Tangle Equiv
open scoped Web

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} (Y : FoamCat P k (B ⊕ Unit))

local notation "a₀" => Y.web.out (Sum.inr ())

/-- The two finite morphisms on the open side. Both cylinders have the
birth-saddle normalization (F 817–825, 1248–1255). -/
def openFootSlide : Y.subdivide (Y.web.next a₀) ≅ Y.subdivide a₀ :=
  (Y.subdivisionIso _).symm ≪≫ Y.subdivisionIso _

private theorem slide_next (p : Option Y.E) :
    (((close.obj (Y.subdivide (Y.web.next a₀))).web.relabel
      (swap (some a₀) none)).next p) = (close.obj (Y.subdivide a₀)).web.next p := by
  change swap (some a₀) none (swap (some (Y.web.next a₀)) none
    (Y.web.addCircle.next ((swap (some a₀) none).symm p))) = _
  simp only [symm_swap, Y.web.addCircle.next.injective.map_swap, Web.addCircle_next_some,
    Web.addCircle_next_none, swap_apply_self]
  rfl

local notation "Zin" => Y.subdivide (Y.web.next a₀)
local notation "Zout" => Y.subdivide a₀
local notation "s₀" => swap (some a₀) none

/-- The straight morphism preserves every remaining marked output (F 822–825). -/
theorem footSlide_web :
    ((close.obj Zin).web.relabel s₀) = (close.obj Zout).web :=
  Web.ext (Equiv.ext (slide_next Y)) (Function.Embedding.ext fun b =>
    show s₀ (some (Y.web.out (.inl b))) = some (Y.web.out (.inl b)) from
      swap_apply_of_ne_of_ne (fun h => Sum.inl_ne_inr (Y.web.out.injective (Option.some.inj h)))
        (Option.some_ne_none _))

/-- The independent straight product morphism. Closing the marked foot leaves
just the relabelling of the two adjacent arcs. Its degree-zero cylinder has
the prescribed positive indicator entries (F 817–825, 1539–1543). -/
def closedFootSlide : close.obj Zin ⟶ close.obj Zout :=
  FoamCat.homMk _ ((footSlide_web Y) ▸ (IsFoam.relabel (P := P) (k := k)
    (close.obj Zin).web s₀).of_eq (sub_self _).symm)

private theorem close_insert (a : Y.E) :
    close.map (Y.subdivisionIso a).hom = ((close.obj Y).subdivisionIso a).hom :=
  FoamCat.hom_ext (Matrix.ext fun σ τ => by
    change ((close.obj Y).web.proj ⬝ (Y.web.insertMat a : Matrix _ _ R)) σ τ =
      (close.obj Y).web.insertMat a σ τ
    rw [Web.proj, Matrix.diagonal_mul, Web.insertMat, Web.insertMat, Web.chi_mul_chi]
    exact Web.chi_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (close_adm Y σ).mp h.1 |>.1, h.2⟩⟩)

private theorem insert_slide :
    close.map (Y.subdivisionIso (Y.web.next a₀)).hom ≫ closedFootSlide Y =
      close.map (Y.subdivisionIso a₀).hom := by
  rw [close_insert, close_insert]
  apply FoamCat.hom_ext
  ext σ τ
  change (((close.obj Y).web.insertMat (Y.web.next a₀) : Matrix _ _ R) ⬝
    (close.obj Zin).web.relabelMat s₀) σ τ = (close.obj Y).web.insertMat a₀ σ τ
  rw [Web.insertMat_mul_apply, Web.relabelMat, Web.insertMat]
  by_cases h : (close.obj Y).web.Adm σ
  · have hc := ((close_adm Y σ).mp h).2
    have ha : (close.obj Zin).web.Adm (Web.extend (σ (Y.web.next a₀)) σ) :=
      (Web.subdivide_adm (close.obj Y).web _ _).mpr ⟨h, rfl⟩
    have hs : Web.extend (σ a₀) σ ∘ (s₀).symm = Web.extend (σ a₀) σ :=
      funext fun x => Web.apply_swap_of_eq
        (show Web.extend (σ a₀) σ (some a₀) = Web.extend (σ a₀) σ none from rfl) x
    rw [Web.chi_pos h, one_mul, and_iff_right ha, and_iff_right h, hc, ← Equiv.eq_comp_symm]
    exact congrArg (fun f : Option Y.E → Bool => (Web.chi (τ = f) : R)) hs
  · simp [Web.chi, h]

/-- Closing the open birth-saddle morphism gives precisely the independently
evaluated product cylinder (F 817–825). -/
theorem close_openFootSlide : close.map (openFootSlide Y).hom = closedFootSlide Y := by
  apply (cancel_epi (close.map (Y.subdivisionIso (Y.web.next a₀)).hom)).mp
  simpa only [← Functor.map_comp, openFootSlide, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc] using (insert_slide Y).symm

/-- At the old representer the open morphism carries its counit to a
foam whose new mate is the straight closed morphism (F 819–825, 1539–1543). -/
theorem footSlide_counit :
    homEquiv (close.obj Zin) Zout (cap Zin ≫ (openFootSlide Y).hom) = closedFootSlide Y := by
  change cup _ ≫ close.map (cap Zin ≫ _) = _
  rw [Functor.map_comp, ← Category.assoc]
  have snake : cup (close.obj Zin) ≫ close.map (cap Zin) = 𝟙 _ := by
    simpa [homEquiv] using (homEquiv (close.obj Zin) Zin).apply_symm_apply (𝟙 _)
  rw [snake, Category.id_comp, close_openFootSlide]

/-- The two end faces of the local comparison, with arbitrary foam arrows
at both ends (F 843–852). -/
theorem footSlide_faces {X X' : FoamCat P k B} (u : X' ⟶ X)
    (f : place.obj X ⟶ Zin) :
    homEquiv X' Zout (place.map u ≫ f ≫ (openFootSlide Y).hom) =
      u ≫ homEquiv X Zin f ≫ closedFootSlide Y := by
  have hu : u ≫ cup X = cup X' ≫ close.map (place.map u) := by
    simpa only [adjunction_unit, Functor.id_map, Functor.comp_map, Functor.id_obj,
      Functor.comp_obj] using adjunction.unit.naturality u
  change cup X' ≫ close.map (place.map u ≫ f ≫ _) = u ≫ (cup X ≫ close.map f) ≫ _
  simp only [Functor.map_comp, Category.assoc, ← close_openFootSlide]
  rw [← Category.assoc u, hu, Category.assoc]

/-- Restriction to a subdisk obtained by sewing spectator cuts keeps the
independently computed cylinder (F 843–849). -/
theorem sew_footSlide {A : Type} (e : A ↪ B) :
    homEquiv _ _ (sewPlaced e (cap Zin ≫ (openFootSlide Y).hom)) =
      (FoamCat.reindex e).map (closedFootSlide Y) :=
  (sew_mate e _).trans (congrArg (FoamCat.reindex e).map (footSlide_counit Y))

omit [Invertible (2 : R)] in
private theorem tensor_relabelMat {C E E' D D' : Type} (W : Web B E) (V : Web C D)
    (e : E ≃ E') (d : D ≃ D') :
    Web.tmul (W.relabelMat e : Matrix _ _ R) (V.relabelMat d) =
      (W.tensor V).relabelMat (sumCongr e d) := by
  ext σ τ
  simp only [Web.tmul, Web.relabelMat, Web.chi_mul_chi, Web.tensor_adm]
  apply Web.chi_congr
  exact ⟨fun ⟨⟨hw, hl⟩, hv, hr⟩ => ⟨⟨hw, hv⟩, funext fun s => match s with
    | .inl j => congrFun hl j
    | .inr j => congrFun hr j⟩, fun ⟨⟨hw, hv⟩, h⟩ =>
      ⟨⟨hw, funext fun j => congrFun h (.inl j)⟩, hv, funext fun j => congrFun h (.inr j)⟩⟩

/-- In a two-slot stack, evaluating the two local slides and sewing the
result has precisely the single relabelling matrix evaluated on the sewn web.
The pairing may join the slots and the projection retains the designated
exterior ends (F 827–839, 843–852). -/
theorem stack_footSlide {C D : Type} (Z : FoamCat P k (C ⊕ Unit))
    (θ : Perm (B ⊕ C)) (keep : D ↪ B ⊕ C) :
    let b := Z.web.out (.inr ())
    let W := (close.obj Zin).web
    let V := (close.obj (Z.subdivide (Z.web.next b))).web
    ((FoamCat.reindex keep).map ((FoamCat.reglue θ).map
      (FoamCat.tensor.map (closedFootSlide Y) (closedFootSlide Z)))).val =
      (((W.tensor V).reglue θ).reindex keep).relabelMat (sumCongr s₀ (swap (some b) none)) := by
  dsimp only
  rw [← Web.reindex_relabelMat, Web.reglue_relabelMat, ← tensor_relabelMat]
  rfl

end ExoticS4.Annular.RadialClosure
