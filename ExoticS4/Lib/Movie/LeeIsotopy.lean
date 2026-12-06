module

public import ExoticS4.Lib.Movie.LeeOrientationSum

/-!
# Transporting Lee orientation coordinates with the filling

An ambient isotopy restricts to a homeomorphism of the two punctured
surfaces. It transports the component Euler numbers, the incoming chart
incidences and the incidence of the fixed link at infinity (F l.1302–1306).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Metric Set Filter
open scoped Manifold Topology ContDiff

variable {L : FramedLink} {H : FramedLink → Type} {B D : BallFilling H L}

/-- Transport the components of the actual punctured surface. -/
def sheetEquiv (d : B.surface.carrier ≃ₜ D.surface.carrier) : Sheet B ≃ Sheet D where
  toFun := d.continuous.connectedComponentsMap
  invFun := d.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (d.symm_apply_apply x)
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (d.apply_symm_apply x)

/-- Euler numbers are invariant under transport of the whole sheet, including
closed components (Ren–Willis equation (12), HTML l.433–438). -/
theorem sheetEuler_eq (d : B.surface.carrier ≃ₜ D.surface.carrier) (c : Sheet B) :
    sheetEuler B c = sheetEuler D (sheetEquiv d c) := by
  let dc := d.subtype (p := fun x => ConnectedComponents.mk x = c)
    (q := fun y => ConnectedComponents.mk y = sheetEquiv d c)
    (fun x => (sheetEquiv d).injective.eq_iff.symm)
  simp only [sheetEuler, dc.toHomotopyEquiv.bettiNumber_eq ℚ 0,
    dc.toHomotopyEquiv.bettiNumber_eq ℚ 1, dc.toHomotopyEquiv.bettiNumber_eq ℚ 2]

variable {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin D.n}

/-- Restrict the terminal diffeomorphism to the surface, using the carrier
equality of the isotopy rather than a new pairing of surface components. -/
def carrierIso (motion : B.IsotopicAlong D Φ e) : B.surface.carrier ≃ₜ D.surface.carrier :=
  (Φ.final.toHomeomorph.image B.surface.carrier).trans
    (Homeomorph.setCongr motion.2.2.2.1.symm)

/-- The component at each incoming link point is transported by the specified
chart correspondence of the isotopy (F l.199–209). -/
theorem input_component_eq (motion : B.IsotopicAlong D Φ e) (i : Fin B.n)
    (x : linkSupport (B.link i)) (y : linkSupport (D.link (e i))) (hy : y.val = x.val) :
    sheetEquiv (carrierIso motion) (inputSheet B i (.mk x)) = inputSheet D (e i) (.mk y) := by
  apply congrArg ConnectedComponents.mk
  apply Subtype.ext
  change Φ.final (B.chart i x.val) = D.chart (e i) y.val
  rw [hy]
  exact ((subset_of_mem_nhdsSet (motion.2.2.1 i)) (sphere_subset_closedBall x.property.2)).symm

/-- The outgoing link stays fixed. Move both readings far enough along each
conical ray that the terminal diffeomorphism is the identity. -/
theorem output_component_eq (motion : B.IsotopicAlong D Φ e)
    (b : EndRadius B) (d : EndRadius D) (c : LinkComponent L) :
    sheetEquiv (carrierIso motion) (b.outputSheet c) = d.outputSheet c := by
  obtain ⟨K, hK, fixed⟩ := motion.1
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E4)
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  let R := max (max b.radius d.radius) r
  have hb : b.radius ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hd : d.radius ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hn : ‖R • z.val‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (b.pos.le.trans hb),
      mem_sphere_zero_iff_norm.mp z.property.2, mul_one]
  have hfix : Φ.final (R • z.val) = R • z.val :=
    (Φ.final_apply _).trans (fixed 1 _ fun hx =>
      (not_lt_of_ge (le_max_right _ _)) (hn ▸ mem_ball_zero_iff.mp (hr hx)))
  calc
    _ = sheetEquiv (carrierIso motion) (.mk (b.ray z ⟨R, hb⟩)) :=
      congrArg _ (b.ray_component z _)
    _ = .mk (d.ray z ⟨R, hd⟩) := congrArg ConnectedComponents.mk (Subtype.ext hfix)
    _ = _ := (d.ray_component z _).symm

attribute [local instance] finite_sheet

private def componentCast {K K' : FramedLink} (h : K = K') :
    LinkComponent K ≃ LinkComponent K' := h ▸ Equiv.refl _

private theorem componentCast_mk {K K' : FramedLink} (h : K = K') (x : linkSupport K) :
    componentCast h (.mk x) = .mk (⟨x.val, h ▸ x.property⟩ : linkSupport K') := by
  subst K'
  rfl

private def inputEquiv (motion : B.IsotopicAlong D Φ e) (i : Fin B.n) :
    LinkComponent (B.link i) ≃ LinkComponent (D.link (e i)) :=
  componentCast (congrArg Sigma.fst (motion.2.1 i).symm)

private theorem input_natural (motion : B.IsotopicAlong D Φ e) (i : Fin B.n)
    (c : LinkComponent (B.link i)) :
    sheetEquiv (carrierIso motion) (inputSheet B i c) =
      inputSheet D (e i) (inputEquiv motion i c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let h : B.link i = D.link (e i) := congrArg Sigma.fst (motion.2.1 i).symm
  change _ = inputSheet D (e i) (componentCast h (.mk x))
  rw [componentCast_mk h x]
  exact input_component_eq motion i _ _ rfl

private theorem incidence_count {A A' S S' : Type} (a : A ≃ A') (s : S ≃ S')
    (f : A → S) (g : A' → S') (h : ∀ x, s (f x) = g (a x)) (c : S) :
    Nat.card {x // f x = c} = Nat.card {y // g y = s c} :=
  Nat.card_congr (a.subtypeEquiv fun x => by rw [← h, s.injective.eq_iff])

/-- The power in each component weight is invariant under an isotopy of
labelled fillings (Ren–Willis equation (12), HTML l.433–438). -/
theorem exponent_eq (motion : B.IsotopicAlong D Φ e) (b : EndRadius B) (d : EndRadius D)
    (c : Sheet B) : exponent B b.outputSheet c =
      exponent D d.outputSheet (sheetEquiv (carrierIso motion) c) := by
  let s := sheetEquiv (carrierIso motion)
  let a := Equiv.sigmaCongr (β₁ := fun i => LinkComponent (B.link i))
    (β₂ := fun j => LinkComponent (D.link j)) e (inputEquiv motion)
  have hi := incidence_count a s (fun x => inputSheet B x.1 x.2)
    (fun y => inputSheet D y.1 y.2) (fun x => input_natural motion x.1 x.2) c
  have ho := incidence_count (Equiv.refl _) s b.outputSheet d.outputSheet
    (output_component_eq motion b d) c
  rw [exponent, exponent, sheetEuler_eq (carrierIso motion), hi, ho]

open Classical in
private theorem weight_eq (motion : B.IsotopicAlong D Φ e) (b : EndRadius B) (d : EndRadius D)
    (v : Sheet D → Bool) :
    weight B b.outputSheet (v ∘ sheetEquiv (carrierIso motion)) = weight D d.outputSheet v := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet D)
  unfold weight
  apply Fintype.prod_equiv (sheetEquiv (carrierIso motion))
  intro c
  rw [exponent_eq motion b d]
  rfl

private theorem tag_apply_eq {t u : Σ K, Label K} (h : t = u) (v : LinkComponent u.1 → Bool) :
    t.2 (v ∘ componentCast (congrArg Sigma.fst h)) = u.2 v := by
  subst u
  rfl

open Classical in
/-- The actual orientation sum is invariant under every compactly supported
ambient isotopy and its specified permutation of the labelled balls
(F l.199–209, 1294–1306; Ren–Willis Proposition 2.8(5)). -/
theorem evaluate_isotopic {B D : BallFilling Label L} {e : Fin B.n ≃ Fin D.n}
    (motion : B.IsotopicAlong D Φ e) : evaluate B = evaluate D := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet D)
  let b := endRadius B
  let d := endRadius D
  let s := sheetEquiv (carrierIso motion)
  let orient := Equiv.arrowCongr s.symm (Equiv.refl Bool)
  funext o
  rw [evaluate, evaluate, operation_apply B b, operation_apply D d]
  symm
  apply Fintype.sum_equiv orient
  intro v
  symm
  change (∏ i, B.label i ((v ∘ s) ∘ inputSheet B i)) *
    (if (v ∘ s) ∘ b.outputSheet = o then weight B b.outputSheet (v ∘ s) else 0) = _
  have hout : (v ∘ s) ∘ b.outputSheet = v ∘ d.outputSheet :=
    funext fun z => congrArg v (output_component_eq motion b d z)
  rw [hout, weight_eq motion b d]
  congr 1
  apply Fintype.prod_equiv e
  intro i
  have hin : (v ∘ s) ∘ inputSheet B i = (v ∘ inputSheet D (e i)) ∘ inputEquiv motion i :=
    funext fun z => congrArg v (input_natural motion i z)
  rw [hin]
  exact tag_apply_eq (motion.2.1 i).symm _

end ExoticS4.Movie.LeeFilling
