import ExoticS4.Lib.Annular.ArcTrace
import ExoticS4.Lib.Homological.DGCat.Yoneda
import ExoticS4.Paper.PlanarHom.Catalan
import ExoticS4.Paper.PlanarHom.Propagation

/-!
# Quantum-degree-one letters in a ribbon-spine cut

Identify the flips of the planar matchings with the undotted degree-one basis
arrows of the reduced matching disk (X l.4030–4058).
-/

namespace ExoticS4.Matching

open Equiv

variable {m : ℕ} {a b : Matching m}

private theorem apply_evenPerm (x : Evens m) : (a.evenPerm b x).val = b.σ (a.σ x.val) :=
  rfl

private theorem flip_even_witnesses
    (h : ((equivPlanarHom m) a).IsFlip ((equivPlanarHom m) b)) :
    ∃ x y : Evens m, x ≠ y ∧ b.σ x.val = a.σ y.val ∧ b.σ y.val = a.σ x.val ∧
      ∀ i, i ≠ x.val → i ≠ a.σ x.val → i ≠ y.val → i ≠ a.σ y.val → b.σ i = a.σ i := by
  obtain ⟨u, v, hvu, hva, huv, hav, hrest⟩ := h
  change v ≠ a.σ u at hva
  change b.σ u = v at huv
  change b.σ (a.σ u) = a.σ v at hav
  change ∀ i, i ≠ u → i ≠ a.σ u → i ≠ v → i ≠ a.σ v → b.σ i = a.σ i at hrest
  have hvuEven : Even v.val ↔ ¬ Even u.val := huv ▸ b.even_apply_iff u
  by_cases hu : Even u.val
  · refine ⟨⟨u, hu⟩, ⟨a.σ v, (a.even_apply_iff v).2 (fun hv => (hvuEven.1 hv) hu)⟩,
      ?_, ?_, ?_, ?_⟩ <;> grind [Matching.σ_σ]
  · refine ⟨⟨a.σ u, (a.even_apply_iff u).2 hu⟩, ⟨v, hvuEven.2 hu⟩,
      ?_, ?_, ?_, ?_⟩ <;> grind [Matching.σ_σ]

/-- An undotted flip exchanges exactly the two even feet of the affected arcs
in the alternating closure (X l.4030–4058). -/
theorem isFlip_iff_evenPerm_eq_swap :
    ((equivPlanarHom m) a).IsFlip ((equivPlanarHom m) b) ↔
      ∃ x y : Evens m, x ≠ y ∧ a.evenPerm b = swap x y := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, hx, hy, hrest⟩ := flip_even_witnesses h
    refine ⟨x, y, hxy, Equiv.ext fun i => ?_⟩
    by_cases hix : i = x
    · subst i
      rw [swap_apply_left]
      exact Subtype.ext (apply_evenPerm x |>.trans (by simp only [← hy, b.σ_σ]))
    by_cases hiy : i = y
    · subst i
      rw [swap_apply_right]
      exact Subtype.ext (apply_evenPerm y |>.trans (by simp only [← hx, b.σ_σ]))
    rw [swap_apply_of_ne_of_ne hix hiy]
    apply Subtype.ext
    rw [apply_evenPerm, hrest, a.σ_σ] <;>
      grind [Matching.even_apply_iff, Equiv.injective, Subtype.ext]
  · rintro ⟨x, y, hxy, hswap⟩
    have hxy' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    have hx : b.σ (a.σ x.val) = y.val := by
      rw [← apply_evenPerm, hswap, swap_apply_left]
    have hy : b.σ (a.σ y.val) = x.val := by
      rw [← apply_evenPerm, hswap, swap_apply_right]
    change ∃ u v, v ≠ u ∧ v ≠ a.σ u ∧ b.σ u = v ∧ b.σ (a.σ u) = a.σ v ∧
      ∀ i, i ≠ u → i ≠ a.σ u → i ≠ v → i ≠ a.σ v → b.σ i = a.σ i
    refine ⟨x.val, a.σ y.val, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => (a.even_apply_iff y.val).1 (h ▸ x.property) y.property
    · exact fun h => hxy' (a.σ.injective h.symm)
    · rw [← hy, b.σ_σ]
    · simpa only [a.σ_σ] using hx
    intro i hix hiax hiay hiy
    have fixed (z : Evens m) (hzx : z.val ≠ x.val) (hzy : z.val ≠ y.val) :
        b.σ (a.σ z.val) = z.val := by
      rw [← apply_evenPerm, hswap, swap_apply_of_ne_of_ne]
      · exact fun h => hzx (congrArg Subtype.val h)
      · exact fun h => hzy (congrArg Subtype.val h)
    by_cases hi : Even i.val
    · have hf := fixed ⟨i, hi⟩ hix (fun h => hiy (h.trans (a.σ_σ y.val).symm))
      exact (congrArg b.σ hf).symm.trans (b.σ_σ (a.σ i))
    · have hf := fixed ⟨a.σ i, (a.even_apply_iff i).2 hi⟩
        (fun h => hiax (by rw [← h, a.σ_σ]))
        (fun h => hiay (by rw [← h, a.σ_σ]))
      simpa only [a.σ_σ] using hf

end ExoticS4.Matching

namespace ExoticS4.Gl2.Annular

open Equiv

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} {m : ℕ} (r : Matching m)

attribute [local instance] Classical.propDecidable

/-- In the reduced matching disk, quantum weight one occurs exactly for the
undotted flip at the two arcs of the alternating closure (X l.4055–4058). -/
theorem arcDegree_eq_one_iff_isFlip (a b : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S = 1 ↔
      S = ∅ ∧ ((Matching.equivPlanarHom m) a).IsFlip ((Matching.equivPlanarHom m) b) := by
  classical
  simp only [Arc₀.degree_eq_one_iff, Matching.toArc_perm, Matching.isFlip_iff_evenPerm_eq_swap]

/-- The weight-one letter space in the matching disk has its undotted basis
vector on a flip and is zero on all other pairs (X l.4055–4058). -/
theorem matchingDisk_homDeg_one (hT : Transcendental k P.teeVal) (a b : Matching m) :
    ((matchingDisk hT r).Hom a b).deg 0 1 =
      if ((Matching.equivPlanarHom m) a).IsFlip ((Matching.equivPlanarHom m) b) then
        Submodule.span k {Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) ∅}
      else ⊥ := by
  classical
  change Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r b) 1 = _
  rw [Arc₀.homDeg_eq_span_image]
  simp only [arcDegree_eq_one_iff_isFlip]
  split_ifs with h <;> simp [h]

open PlanarHom in
/-- The outermost letter of an actual cut word has its undotted weight-one
line in the matching disk at that port (X l.4055–4058, 4072–4078). -/
theorem matchingDisk_endFace_homDeg_one (hT : Transcendental k P.teeVal)
    {E : Type*} [DecidableEq E] {S : Spine E} (w : S.Word) (p : E × Bool)
    (arity : S.k p.1 = 2 * m) {a₀ b₀ : PlanarHom.Matching (S.k p.1)}
    (ha : endAt? p.2 (w.bar p.1) = some a₀)
    (hb : endAt? p.2 (S.endFace w.bar p p.1) = some b₀) :
    let a := (Matching.equivPlanarHom m).symm (arity ▸ a₀)
    let b := (Matching.equivPlanarHom m).symm (arity ▸ b₀)
    ((matchingDisk hT r).Hom a b).deg 0 1 =
      Submodule.span k {Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) ∅} := by
  have hflip := w.endFace_isFlip p ha hb
  have hcast {n n' : ℕ} (e : n = n') {u v : PlanarHom.Matching n} (h : u.IsFlip v) :
      (e ▸ u : PlanarHom.Matching n').IsFlip (e ▸ v) := by
    cases e
    exact h
  dsimp only
  rw [matchingDisk_homDeg_one r hT, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ite_eq_left (hcast arity hflip)]

open DGCat in
private theorem representable_oneLetter {C : DGCat k} (a b : C.Obj)
    (f : (C.Hom a b).V) {q : ℤ} (hf : f ∈ (C.Hom a b).deg 0 q)
    (hclosed : (C.Hom a b).d f = 0) :
    let L := C.yoneda a
    let M := C.coyoneda b
    let x : (barLayer M L 1).V :=
      layerGen M (barStep C L.obj) b (C.id b) (barGen C L.obj b a f (C.id a))
    barLayerIncl M L 1 x ∈ (barTensor M L).deg (-1) q ∧
      (barTensor M L).d (barLayerIncl M L 1 x) =
        barLayerIncl M L 0 (layerGen M L.obj b (C.id b) f - layerGen M L.obj a f (C.id a)) := by
  let L := C.yoneda a
  let M := C.coyoneda b
  let x : (barLayer M L 1).V :=
    layerGen M (barStep C L.obj) b (C.id b) (barGen C L.obj b a f (C.id a))
  refine ⟨barLayerIncl_mem M L 1 ?_, ?_⟩
  · refine layerGen_mem M (barStep C L.obj) b (C.id_deg b) ?_ (zero_add (-1)) (zero_add q)
    exact barGen_mem L.obj b a
      (show f ∈ (C.Hom a b).deg ((-1 : ℤ) + 1) q by simpa only [neg_add_cancel] using hf)
      (C.id_deg a) (add_zero (-1)) (add_zero q)
  have hOuter : barOuter M L 0 x =
      layerGen M L.obj b (C.id b) f - layerGen M L.obj a f (C.id a) := by
    change barOuterW M L.obj (barFaceZero L)
      (layerGen M (barStep C L.obj) b (C.id b) (barGen C L.obj b a f (C.id a))) = _
    rw [barOuterW_gen, barFaceZero_gen, barActRightL_gen]
    change layerGen M L.obj b ((C.Hom b b).sgn (C.id b)) (C.compL a a b f (C.id a)) -
      layerGen M L.obj a (C.compL a b b ((C.Hom b b).sgn (C.id b)) f) (C.id a) = _
    rw [C.sgn_id b, C.compL_id, C.id_compL]
  have hint : (barLayer M L 1).d x = 0 := by
    change (layerW M (barStep C L.obj)).d
      (layerGen M (barStep C L.obj) b (C.id b) (barGen C L.obj b a f (C.id a))) = 0
    have hleft : (L.obj a).d (C.id a) = 0 := C.id_closed a
    have hright : (M.obj b).d (C.id b) = 0 := C.id_closed b
    simp only [layerW_d_gen, barStep_d_gen, hleft, hright, hclosed, map_zero, neg_zero, sub_zero,
      zero_add, LinearMap.zero_apply]
  change (barTensor M L).d (barLayerIncl M L 1 x) = _
  rw [barTensor_d_layerIncl_succ M L 0, hint, map_zero, zero_add, hOuter]

open DGCat in
/-- The length-one word between the two representable closures has combined
degree zero and its two end faces are the undotted closures with coefficients
`+1` and `-1` (X l.4039–4058, 4072–4078). The length-zero summands are indexed
by the retained matching, so the two terms have distinct indices. -/
theorem matchingDisk_oneFlip_endFaces (hT : Transcendental k P.teeVal) (a b : Matching m)
    (h : ((Matching.equivPlanarHom m) a).IsFlip ((Matching.equivPlanarHom m) b)) :
    let C := matchingDisk hT r
    let L := C.yoneda a
    let M := C.coyoneda b
    let f : (C.Hom a b).V := Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) ∅
    let x : (barLayer M L 1).V :=
      layerGen M (barStep C L.obj) b (C.id b) (barGen C L.obj b a f (C.id a))
    barLayerIncl M L 1 x ∈ (barTensor M L).deg (-1) 1 ∧ f ≠ 0 ∧
      (barTensor M L).d (barLayerIncl M L 1 x) =
        barLayerIncl M L 0 (layerGen M L.obj b (C.id b) f - layerGen M L.obj a f (C.id a)) := by
  let f : ((matchingDisk hT r).Hom a b).V :=
    Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) ∅
  have hf : f ∈ ((matchingDisk hT r).Hom a b).deg 0 1 := by
    rw [matchingDisk_homDeg_one r hT, ite_eq_left h]
    change f ∈ Submodule.span k
      {Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) ∅}
    exact Submodule.subset_span (Set.mem_singleton _)
  have hfaces := representable_oneLetter (C := matchingDisk hT r) a b f hf rfl
  exact ⟨hfaces.1, (Arc₀.linearIndependent_dotted₀ hT _ _).ne_zero ∅, hfaces.2⟩

end ExoticS4.Gl2.Annular
