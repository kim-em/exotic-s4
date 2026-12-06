module

public import ExoticS4.Lib.Movie.LeeGraft

/-!
# The Lee operation of one embedded disjoint union

The two closed carriers determine the sheet decomposition of the union.
The input charts and the common radial end determine the incidences in that
decomposition (F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Function Metric Topology
open scoped BigOperators ContinuousMap TensorProduct

/-- A single embedded union, with its actual input charts and corresponding link
types. The disjoint carriers allow each component to retain its own weight
(F l.1294–1306). -/
structure IsSpectatorUnion {L K M : FramedLink}
    (D : BallFilling Label L) (S : BallFilling Label K) (T : BallFilling Label M)
    (a : Fin T.n ≃ Fin D.n ⊕ Fin S.n) : Prop where
  carrier : T.surface.carrier = D.surface.carrier ∪ S.surface.carrier
  disjoint : Disjoint D.surface.carrier S.surface.carrier
  left_link : ∀ j, D.link j = T.link (a.symm (.inl j))
  right_link : ∀ j, S.link j = T.link (a.symm (.inr j))
  left_chart : ∀ j, EqOn (D.chart j) (T.chart (a.symm (.inl j))) (closedBall 0 1)
  right_chart : ∀ j, EqOn (S.chart j) (T.chart (a.symm (.inr j))) (closedBall 0 1)

private def includedComponent {X : Type} [TopologicalSpace X] {A C : Set X}
    (h : A ⊆ C) : ConnectedComponents A → ConnectedComponents C :=
  (continuous_inclusion h).connectedComponentsMap

private theorem clopen_left {X : Type} [TopologicalSpace X] {A B C : Set X}
    (hC : C = A ∪ B) (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    IsClopen ((Subtype.val : C → X) ⁻¹' A) := by
  have hcompl : ((Subtype.val : C → X) ⁻¹' A)ᶜ = (Subtype.val : C → X) ⁻¹' B := by
    ext x
    exact ⟨fun hx => (show x.val ∈ A ∪ B from hC ▸ x.property).resolve_left hx,
      fun hx hy => Set.disjoint_left.mp hd hy hx⟩
  exact ⟨hA.preimage continuous_subtypeVal,
    isClosed_compl_iff.mp (hcompl.symm ▸ hB.preimage continuous_subtypeVal)⟩

private theorem image_component_inclusion {X : Type} [TopologicalSpace X] {A C : Set X}
    (h : A ⊆ C) (ho : IsClopen ((Subtype.val : C → X) ⁻¹' A)) (x : A) :
    inclusion h '' connectedComponent x = connectedComponent (inclusion h x) := by
  have hr : A ⊆ range (Subtype.val : C → X) := by simpa [Subtype.range_coe] using h
  let e : ((Subtype.val : C → X) ⁻¹' A : Set C) ≃ₜ A :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange hr
  have hp (t : A) : (e.symm t).val = inclusion h t :=
    Subtype.ext (congrArg (Subtype.val : A → X) (e.apply_symm_apply t))
  have he := e.symm.image_connectedComponentIn (mem_univ x)
  rw [connectedComponentIn_univ, image_univ, e.symm.range_coe, connectedComponentIn_univ] at he
  have hc : inclusion h '' connectedComponent x =
      Subtype.val '' connectedComponent (e.symm x) := by
    rw [← he, image_image]
    simp only [hp]
  rw [hc, ← connectedComponentIn_eq_image (e.symm x).property,
    ho.connectedComponentIn_eq (e.symm x).property, hp]

private theorem includedComponent_injective {X : Type} [TopologicalSpace X] {A C : Set X}
    (h : A ⊆ C) (ho : IsClopen ((Subtype.val : C → X) ⁻¹' A)) :
    Injective (includedComponent h) := by
  intro p q hpq
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
  change ConnectedComponents.mk (inclusion h x) = ConnectedComponents.mk (inclusion h y) at hpq
  rw [ConnectedComponents.coe_eq_coe, ← image_component_inclusion h ho,
    ← image_component_inclusion h ho] at hpq
  exact ConnectedComponents.coe_eq_coe.mpr
    ((show Injective (inclusion h) from inclusion_injective h).image_injective hpq)

private theorem includedComponent_disjoint {X : Type} [TopologicalSpace X] {A B C : Set X}
    (hA : A ⊆ C) (hB : B ⊆ C) (hd : Disjoint A B)
    (ho : IsClopen ((Subtype.val : C → X) ⁻¹' A)) (p : ConnectedComponents A)
    (q : ConnectedComponents B) : includedComponent hA p ≠ includedComponent hB q := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
  intro h
  change ConnectedComponents.mk (inclusion hA x) = ConnectedComponents.mk (inclusion hB y) at h
  have hy := ho.connectedComponent_subset (show (inclusion hA x : C).val ∈ A from x.property)
    (ConnectedComponents.coe_eq_coe'.mp h.symm)
  exact Set.disjoint_left.mp hd hy y.property

private theorem unionLeft {X : Type} {A B C : Set X} (hC : C = A ∪ B) : A ⊆ C :=
  hC.symm ▸ subset_union_left

private theorem unionRight {X : Type} {A B C : Set X} (hC : C = A ∪ B) : B ⊆ C :=
  hC.symm ▸ subset_union_right

@[no_expose] private def splitComponents {X : Type} [TopologicalSpace X] {A B C : Set X}
    (hC : C = A ∪ B) (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ConnectedComponents C ≃ ConnectedComponents A ⊕ ConnectedComponents B := by
  let f := includedComponent (unionLeft hC)
  let g := includedComponent (unionRight hC)
  have ho := clopen_left hC hA hB hd
  have ho' := clopen_left (hC.trans (union_comm _ _)) hB hA hd.symm
  refine (Equiv.ofBijective (Sum.elim f g) ⟨?_, ?_⟩).symm
  · rintro (p | q) (p' | q') h
    · exact congrArg Sum.inl (includedComponent_injective _ ho h)
    · exact (includedComponent_disjoint _ _ hd ho p q' h).elim
    · exact (includedComponent_disjoint _ _ hd ho p' q h.symm).elim
    · exact congrArg Sum.inr (includedComponent_injective _ ho' h)
  · intro p
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
    rcases (show x.val ∈ A ∪ B from hC ▸ x.property) with hx | hx
    · exact ⟨.inl (.mk ⟨x.val, hx⟩), rfl⟩
    · exact ⟨.inr (.mk ⟨x.val, hx⟩), rfl⟩

private theorem splitComponents_symm_inl {X : Type} [TopologicalSpace X] {A B C : Set X}
    (hC : C = A ∪ B) (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (c : ConnectedComponents A) :
    (splitComponents hC hA hB hd).symm (.inl c) = includedComponent (unionLeft hC) c := rfl

private theorem splitComponents_symm_inr {X : Type} [TopologicalSpace X] {A B C : Set X}
    (hC : C = A ∪ B) (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (c : ConnectedComponents B) :
    (splitComponents hC hA hB hd).symm (.inr c) = includedComponent (unionRight hC) c := rfl

namespace IsSpectatorUnion

variable {L K M : FramedLink} {D : BallFilling Label L} {S : BallFilling Label K}
  {T : BallFilling Label M} {a : Fin T.n ≃ Fin D.n ⊕ Fin S.n}
  (u : IsSpectatorUnion D S T a)

private def commonRadius (D : BallFilling Label L) (S : BallFilling Label K)
    (T : BallFilling Label M) : ℝ :=
  max (endRadius T).radius (max (endRadius D).radius (endRadius S).radius)

private def endAt {P : FramedLink} (F : BallFilling Label P) {r : ℝ}
    (h : (endRadius F).radius ≤ r) : EndRadius F :=
  ⟨r, (endRadius F).pos.trans_le h, fun x hx => (endRadius F).cone x (h.trans hx)⟩

private def unionEnd (D : BallFilling Label L) (S : BallFilling Label K)
    (T : BallFilling Label M) : EndRadius T :=
  endAt T (r := commonRadius D S T) (le_max_left _ _)

private def leftEnd (D : BallFilling Label L) (S : BallFilling Label K)
    (T : BallFilling Label M) : EndRadius D :=
  endAt D (r := commonRadius D S T) ((le_max_left _ _).trans (le_max_right _ _))

private def rightEnd (D : BallFilling Label L) (S : BallFilling Label K)
    (T : BallFilling Label M) : EndRadius S :=
  endAt S (r := commonRadius D S T) ((le_max_right _ _).trans (le_max_right _ _))

private theorem mem_endPoint {P : FramedLink} {F : BallFilling Label P} (e : EndRadius F)
    {x : E4} (hx : x ∈ sphere (0 : E4) 1) :
    x ∈ linkSupport P ↔ e.radius • x ∈ F.surface.carrier := by
  have hn : ‖e.radius • x‖ = e.radius := by
    simp [norm_smul, Real.norm_of_nonneg e.pos.le, mem_sphere_zero_iff_norm.mp hx]
  rw [e.cone _ hn.ge, P.smul_mem_cone _ e.pos]
  exact ⟨And.left, fun h => ⟨h, hx⟩⟩

include u in
/-- At a common conical cutoff the outgoing link is the actual split link
(F l.1294–1306). -/
theorem boundary_union : linkSupport M = linkSupport L ∪ linkSupport K := by
  ext x
  by_cases hx : x ∈ sphere (0 : E4) 1
  · rw [mem_union, mem_endPoint (unionEnd D S T) hx, mem_endPoint (leftEnd D S T) hx,
      mem_endPoint (rightEnd D S T) hx]
    change commonRadius D S T • x ∈ T.surface.carrier ↔
      commonRadius D S T • x ∈ D.surface.carrier ∨ commonRadius D S T • x ∈ S.surface.carrier
    rw [u.carrier, mem_union]
  · exact iff_of_false (fun h => hx h.2) (fun h => h.elim (fun h => hx h.2) (fun h => hx h.2))

include u in
private theorem boundary_disjoint : Disjoint (linkSupport L) (linkSupport K) :=
  Set.disjoint_left.mpr fun _ hL hK =>
    Set.disjoint_left.mp u.disjoint ((mem_endPoint (leftEnd D S T) hL.2).mp hL)
      ((mem_endPoint (rightEnd D S T) hK.2).mp hK)

private theorem closed_linkSupport (P : FramedLink) : IsClosed (linkSupport P) :=
  (isCompact_iff_compactSpace.mpr inferInstance).isClosed

/-- The component equivalence of the actual split outgoing link
(F l.1294–1306). -/
@[no_expose] def splitBoundary : LinkComponent M ≃ LinkComponent L ⊕ LinkComponent K :=
  splitComponents u.boundary_union (closed_linkSupport L) (closed_linkSupport K) u.boundary_disjoint

/-- The component equivalence of the actual embedded spectator union
(F l.1294–1306). -/
@[no_expose] def splitSheets : Sheet T ≃ Sheet D ⊕ Sheet S :=
  splitComponents u.carrier D.isFramedSurface.isClosed S.isFramedSurface.isClosed u.disjoint

private theorem left_output (z : LinkComponent L) :
    (endRadius T).outputSheet (u.splitBoundary.symm (.inl z)) =
      u.splitSheets.symm (.inl ((endRadius D).outputSheet z)) := by
  rw [(endRadius T).outputSheet_eq (unionEnd D S T), (endRadius D).outputSheet_eq (leftEnd D S T)]
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext rfl

private theorem right_output (z : LinkComponent K) :
    (endRadius T).outputSheet (u.splitBoundary.symm (.inr z)) =
      u.splitSheets.symm (.inr ((endRadius S).outputSheet z)) := by
  rw [(endRadius T).outputSheet_eq (unionEnd D S T), (endRadius S).outputSheet_eq (rightEnd D S T)]
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext rfl

private def componentCast {P Q : FramedLink} (h : P = Q) : LinkComponent P ≃ LinkComponent Q :=
  h ▸ Equiv.refl _

private theorem componentCast_mk {P Q : FramedLink} (h : P = Q) (x : linkSupport P) :
    componentCast h (.mk x) = .mk (⟨x.val, h ▸ x.property⟩ : linkSupport Q) := by
  subst Q
  rfl

private theorem left_input (j : Fin D.n) (z : LinkComponent (D.link j)) :
    inputSheet T (a.symm (.inl j)) (componentCast (u.left_link j) z) =
      u.splitSheets.symm (.inl (inputSheet D j z)) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  rw [componentCast_mk]
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext (u.left_chart j (sphere_subset_closedBall x.property.2)).symm

private theorem right_input (j : Fin S.n) (z : LinkComponent (S.link j)) :
    inputSheet T (a.symm (.inr j)) (componentCast (u.right_link j) z) =
      u.splitSheets.symm (.inr (inputSheet S j z)) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  rw [componentCast_mk]
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext (u.right_chart j (sphere_subset_closedBall x.property.2)).symm

/-- Restrict the union's input labels to the first block of actual input balls
(F l.1294–1306). -/
@[no_expose] def leftLabels (v : ∀ j, Label (T.link j)) (j : Fin D.n) : Label (D.link j) :=
  fun s => v (a.symm (.inl j)) (s ∘ (componentCast (u.left_link j)).symm)

/-- Restrict the union's input labels to the spectator's actual input balls
(F l.1294–1306). -/
@[no_expose] def rightLabels (v : ∀ j, Label (T.link j)) (j : Fin S.n) : Label (S.link j) :=
  fun s => v (a.symm (.inr j)) (s ∘ (componentCast (u.right_link j)).symm)

@[no_expose] private def componentHomeomorph {X : Type} [TopologicalSpace X] {A C : Set X}
    (h : A ⊆ C) (ho : IsClopen ((Subtype.val : C → X) ⁻¹' A)) (c : ConnectedComponents A) :
    {x : A // ConnectedComponents.mk x = c} ≃ₜ
      {y : C // ConnectedComponents.mk y = includedComponent h c} := by
  have hyA (y : {y : C // ConnectedComponents.mk y = includedComponent h c}) :
      y.val.val ∈ A := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ho.connectedComponent_subset (show (inclusion h x).val ∈ A from x.property)
      (ConnectedComponents.coe_eq_coe'.mp y.property)
  have hyC (y : {y : C // ConnectedComponents.mk y = includedComponent h c}) :
      ConnectedComponents.mk (⟨y.val.val, hyA y⟩ : A) = c :=
    includedComponent_injective h ho y.property
  exact {
    toFun := fun x => ⟨inclusion h x.val, congrArg (includedComponent h) x.property⟩
    invFun := fun y => ⟨⟨y.val.val, hyA y⟩, hyC y⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_inclusion h).comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := (((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
      hyA).subtype_mk hyC) }

private theorem left_euler (c : Sheet D) :
    sheetEuler T (u.splitSheets.symm (.inl c)) = sheetEuler D c := by
  let e := componentHomeomorph (unionLeft u.carrier)
    (clopen_left u.carrier D.isFramedSurface.isClosed S.isFramedSurface.isClosed u.disjoint) c
  change sheetEuler T (includedComponent (unionLeft u.carrier) c) = _
  simp only [sheetEuler, e.toHomotopyEquiv.bettiNumber_eq ℚ 0,
    e.toHomotopyEquiv.bettiNumber_eq ℚ 1, e.toHomotopyEquiv.bettiNumber_eq ℚ 2]

private theorem right_euler (c : Sheet S) :
    sheetEuler T (u.splitSheets.symm (.inr c)) = sheetEuler S c := by
  let e := componentHomeomorph (unionRight u.carrier)
    (clopen_left (u.carrier.trans (union_comm _ _)) S.isFramedSurface.isClosed
      D.isFramedSurface.isClosed u.disjoint.symm) c
  change sheetEuler T (includedComponent (unionRight u.carrier) c) = _
  simp only [sheetEuler, e.toHomotopyEquiv.bettiNumber_eq ℚ 0,
    e.toHomotopyEquiv.bettiNumber_eq ℚ 1, e.toHomotopyEquiv.bettiNumber_eq ℚ 2]

@[no_expose] private def splitInputs : InputCircle T ≃ InputCircle D ⊕ InputCircle S :=
  (((Equiv.sigmaCongrRight fun j => componentCast (u.left_link j)).sumCongr
      (Equiv.sigmaCongrRight fun j => componentCast (u.right_link j))).trans
    ((Equiv.sumSigmaDistrib (fun j => LinkComponent (T.link (a.symm j)))).symm.trans
      (Equiv.sigmaCongr a.symm fun _ => Equiv.refl _))).symm

private theorem card_left {A B C X Y Z : Type} (i : A ≃ B ⊕ C) (s : X ≃ Y ⊕ Z)
    (f : A → X) (g : B → Y) (h : C → Z)
    (hl : ∀ z, f (i.symm (.inl z)) = s.symm (.inl (g z)))
    (hr : ∀ z, f (i.symm (.inr z)) = s.symm (.inr (h z))) (c : Y) :
    Nat.card {z // f z = s.symm (.inl c)} = Nat.card {z // g z = c} := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun z => ⟨i.symm (.inl z.val), (hl z.val).trans
    (congrArg (s.symm ∘ Sum.inl) z.property)⟩) ⟨?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (Sum.inl.inj (i.symm.injective (congrArg Subtype.val hxy)))
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := i.symm.surjective x
    cases z with
    | inl z =>
      exact ⟨⟨z, Sum.inl.inj (s.symm.injective ((hl z).symm.trans hx))⟩, rfl⟩
    | inr z => exact (Sum.inr_ne_inl (s.symm.injective ((hr z).symm.trans hx))).elim

private theorem card_right {A B C X Y Z : Type} (i : A ≃ B ⊕ C) (s : X ≃ Y ⊕ Z)
    (f : A → X) (g : B → Y) (h : C → Z)
    (hl : ∀ z, f (i.symm (.inl z)) = s.symm (.inl (g z)))
    (hr : ∀ z, f (i.symm (.inr z)) = s.symm (.inr (h z))) (c : Z) :
    Nat.card {z // f z = s.symm (.inr c)} = Nat.card {z // h z = c} :=
  card_left (i.trans (Equiv.sumComm _ _)) (s.trans (Equiv.sumComm _ _)) f h g hr hl c

private theorem left_exponent (c : Sheet D) :
    exponent T (endRadius T).outputSheet (u.splitSheets.symm (.inl c)) =
      exponent D (endRadius D).outputSheet c := by
  have hOut := card_left u.splitBoundary u.splitSheets _ _ _ u.left_output u.right_output c
  have hIn := card_left u.splitInputs u.splitSheets
    (fun x => inputSheet T x.1 x.2) (fun x => inputSheet D x.1 x.2) (fun x => inputSheet S x.1 x.2)
    (fun x => u.left_input x.1 x.2) (fun x => u.right_input x.1 x.2) c
  rw [exponent, exponent, u.left_euler, hOut, hIn]

private theorem right_exponent (c : Sheet S) :
    exponent T (endRadius T).outputSheet (u.splitSheets.symm (.inr c)) =
      exponent S (endRadius S).outputSheet c := by
  have hOut := card_right u.splitBoundary u.splitSheets _ _ _ u.left_output u.right_output c
  have hIn := card_right u.splitInputs u.splitSheets
    (fun x => inputSheet T x.1 x.2) (fun x => inputSheet D x.1 x.2) (fun x => inputSheet S x.1 x.2)
    (fun x => u.left_input x.1 x.2) (fun x => u.right_input x.1 x.2) c
  rw [exponent, exponent, u.right_euler, hOut, hIn]

attribute [local instance] finite_sheet

open Classical in
private theorem split_weight (p : Sheet D → Bool) (q : Sheet S → Bool) :
    weight T (endRadius T).outputSheet (Sum.elim p q ∘ u.splitSheets) =
      weight D (endRadius D).outputSheet p * weight S (endRadius S).outputSheet q := by
  let := Fintype.ofFinite (Sheet D)
  let := Fintype.ofFinite (Sheet S)
  let := Fintype.ofFinite (Sheet T)
  unfold weight
  rw [← u.splitSheets.symm.prod_comp, Fintype.prod_sum_type]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
    u.left_exponent, u.right_exponent]

open Classical in
private theorem split_labelProducts (v : ∀ j, Label (T.link j))
    (p : Sheet D → Bool) (q : Sheet S → Bool) :
    (∏ j, v j ((Sum.elim p q ∘ u.splitSheets) ∘ inputSheet T j)) =
      (∏ j, u.leftLabels v j (p ∘ inputSheet D j)) *
        ∏ j, u.rightLabels v j (q ∘ inputSheet S j) := by
  rw [← a.symm.prod_comp, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    apply congrArg (v (a.symm (.inl j)))
    funext z
    have h := u.left_input j ((componentCast (u.left_link j)).symm z)
    simpa [Function.comp_def] using congrArg (Sum.elim p q ∘ u.splitSheets) h
  · apply Finset.prod_congr rfl
    intro j _
    apply congrArg (v (a.symm (.inr j)))
    funext z
    have h := u.right_input j ((componentCast (u.right_link j)).symm z)
    simpa [Function.comp_def] using congrArg (Sum.elim p q ∘ u.splitSheets) h

private theorem split_output (p : Sheet D → Bool) (q : Sheet S → Bool)
    (o : LinkComponent M → Bool) :
    (Sum.elim p q ∘ u.splitSheets) ∘ (endRadius T).outputSheet = o ↔
      p ∘ (endRadius D).outputSheet = o ∘ u.splitBoundary.symm ∘ Sum.inl ∧
      q ∘ (endRadius S).outputSheet = o ∘ u.splitBoundary.symm ∘ Sum.inr := by
  constructor
  · intro h
    constructor
    · funext z
      simpa [Function.comp_def, u.left_output z] using
        congrFun h (u.splitBoundary.symm (.inl z))
    · funext z
      simpa [Function.comp_def, u.right_output z] using
        congrFun h (u.splitBoundary.symm (.inr z))
  · intro h
    funext z
    obtain ⟨z, rfl⟩ := u.splitBoundary.symm.surjective z
    cases z with
    | inl z => simpa [Function.comp_def, u.left_output z] using congrFun h.1 z
    | inr z => simpa [Function.comp_def, u.right_output z] using congrFun h.2 z

set_option maxHeartbeats 1000000 in
-- Reindexing the three finite orientation sums elaborates their dependent label types.
open Classical in
/-- The operation of the actual embedded union factors for arbitrary labels
of all its balls. No restriction on the number or connectedness of spectator
sheets is needed (F l.1294–1306, 1351–1354). -/
theorem operation_union (v : ∀ j, Label (T.link j)) :
    operation T v = splitOrientationLabels u.splitBoundary
      (operation D (u.leftLabels v) ⊗ₜ[ℚ] operation S (u.rightLabels v)) := by
  let := Fintype.ofFinite (Sheet T)
  let := Fintype.ofFinite (Sheet D)
  let := Fintype.ofFinite (Sheet S)
  funext o
  rw [splitOrientationLabels_tmul, operation_apply T (endRadius T),
    operation_apply D (endRadius D), operation_apply S (endRadius S),
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e := (Equiv.sumArrowEquivProdArrow (Sheet D) (Sheet S) Bool).symm.trans
    (Equiv.arrowCongr u.splitSheets.symm (Equiv.refl Bool))
  symm
  apply Fintype.sum_equiv e
  rintro ⟨p, q⟩
  change _ = (∏ j, v j ((Sum.elim p q ∘ u.splitSheets) ∘ inputSheet T j)) *
    (if (Sum.elim p q ∘ u.splitSheets) ∘ (endRadius T).outputSheet = o then
      weight T (endRadius T).outputSheet (Sum.elim p q ∘ u.splitSheets) else 0)
  rw [u.split_labelProducts, u.split_weight, u.split_output]
  by_cases hp : p ∘ (endRadius D).outputSheet = o ∘ u.splitBoundary.symm ∘ Sum.inl <;>
    by_cases hq : q ∘ (endRadius S).outputSheet = o ∘ u.splitBoundary.symm ∘ Sum.inr <;>
    simp [hp, hq, mul_mul_mul_comm]

@[no_expose] private def reindexLabel {P Q : FramedLink}
    (e : LinkComponent P ≃ LinkComponent Q) : Label Q ≃ Label P :=
  Equiv.arrowCongr (Equiv.arrowCongr e.symm (Equiv.refl Bool)) (Equiv.refl ℚ)

@[no_expose] private def labelBlocks :
    (∀ j, Label (T.link j)) ≃ (∀ j, Label (D.link j)) × (∀ j, Label (S.link j)) :=
  (Equiv.piCongrLeft' (fun j => Label (T.link j)) a).trans
    ((Equiv.sumPiEquivProdPi (fun j => Label (T.link (a.symm j)))).trans
      ((Equiv.piCongrRight fun j => reindexLabel (componentCast (u.left_link j))).prodCongr
        (Equiv.piCongrRight fun j => reindexLabel (componentCast (u.right_link j)))))

/-- Assemble the two tuples of labels in the union's actual input order
(F l.1294–1306). -/
@[no_expose] def assembleLabels (v : ∀ j, Label (D.link j)) (w : ∀ j, Label (S.link j)) :
    ∀ j, Label (T.link j) :=
  u.labelBlocks.symm (v, w)

/-- Evaluate a single embedded union of the graft and a spectator, on every
spectator label tuple. The connected graft law substitutes the inner filling's
Lee label into the shell (F l.1294–1306, 1351–1354). -/
theorem operation_union_graft {B : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)}
    (graftLaw : operation D D.label = operation B (Function.update B.label i (operation G G.label)))
    (w : ∀ j, Label (S.link j)) :
    operation T (u.assembleLabels D.label w) = operationWithSpectator S u.splitBoundary
      (operation B (Function.update B.label i (operation G G.label))) w := by
  rw [u.operation_union, ← graftLaw]
  have h := u.labelBlocks.apply_symm_apply (D.label, w)
  have hL : u.leftLabels (u.assembleLabels D.label w) = D.label := congrArg Prod.fst h
  have hR : u.rightLabels (u.assembleLabels D.label w) = w := congrArg Prod.snd h
  rw [hL, hR]
  funext o
  rfl

end IsSpectatorUnion

end ExoticS4.Movie.LeeFilling
