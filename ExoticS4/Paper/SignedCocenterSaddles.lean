module

public import ExoticS4.Paper.AnnularComparisonAssembly
public import ExoticS4.Lib.Annular.MarkedCocenter
public import ExoticS4.Lib.Strict.TraceSlide

/-!
# Testing the outer-mark bound on the signed disk itself

The marked power excision already spans by unbarred web endomorphisms. It
therefore suffices to place degree-two diagonal foams and the two orders of
each restorative saddle in that disk. The strict trace supplies their cyclic
identification before applying the specified gluing (X 4447–4464).
-/

@[expose] public noncomputable section

namespace ExoticS4.SignedPowerExcision

open CategoryTheory Gl2 Gl2.Annular Strict

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : ExoticS4.Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut) {P Q : List Bool} (i : SignedCutIndex P Q)
  (r : Matching i.pairs)

local notation "J" => T.disk i.pairs
local notation "Δ" => Bimodule.diagonal J
local notation "W" => T.web (m := i.pairs)
local notation "A" => Matching.toArc pig k r
local notation "D" => matchingDisk hT r

private theorem cyclic_pair {Z : DGCat k} {a b : Z.Obj}
    (f : Trace.DiskArrow (C := Z) a b 1) (g : Trace.DiskArrow b a 1) :
    (Trace.insertZeroHom (Bimodule.diagonal Z) a).mapH
      ((Z.Hom a a).cls (g.comp f).val (g.comp f).closed) =
    (Trace.insertZeroHom (Bimodule.diagonal Z) b).mapH
      ((Z.Hom b b).cls (f.comp g).val (f.comp g).closed) := by
  let P := Bimodule.diagonal Z
  refine ((Trace.insertZeroHom P a).mapH_cls _ (g.comp f).closed).trans
    (Eq.trans ?_ ((Trace.insertZeroHom P b).mapH_cls _ (f.comp g).closed).symm)
  have slide := Trace.cls_actL_eq_cls_actR (Bimodule.diagonal Z) a b (f := g.val)
    (x := f.val) g.deg f.deg g.closed f.closed
  simp only [Int.mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at slide
  exact slide

include E

/-- A local test for the geometric estimate. Only diagonal degree two needs
to be covered. The two products are compared with independently placed closed
saddles before the signed trace (X 4454–4459). -/
theorem bound_of_placed_saddles
    (read : ∀ a : Matching i.pairs, ((D).Hom a a).V →ₗ[k] ((J).Hom (W a) (W a)).H)
    (covers : ∀ a, ((J).Hom (W a) (W a)).Hdeg 0 2 ≤ (Arc₀.homDeg hT (A a) (A a) 2).map (read a))
    (saddles : ∀ (a : Matching i.pairs) (p : Matching.ParentPair a),
      ∃ (f : Trace.DiskArrow (C := J) (W a) (W p.flip) 1) (g : Trace.DiskArrow (W p.flip) (W a) 1),
        read a (Arc₀.dotted₀ hT (A a) (A p.flip) ∅ ≫ Arc₀.dotted₀ hT (A p.flip) (A a) ∅) =
          ((J).Hom (W a) (W a)).cls (g.comp f).val (g.comp f).closed ∧
        read p.flip (Arc₀.dotted₀ hT (A p.flip) (A a) ∅ ≫ Arc₀.dotted₀ hT (A a) (A p.flip) ∅) =
          ((J).Hom (W p.flip) (W p.flip)).cls (f.comp g).val (f.comp g).closed) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * i.pairs) 2 := by
  let insert a := Trace.insertZeroHom Δ (W a)
  let post a := ((E.glue i).comp (insert a)).mapH
  let dots a := (post a).comp (read a)
  have bal : RestorativeBalance hT r dots := by
    intro a p
    obtain ⟨f, g, hf, hg⟩ := saddles a p
    change post a (read a _) = post p.flip (read p.flip _)
    rw [hf, hg]
    exact ((E.glue i).mapH_comp (insert a) _).trans
      ((congrArg (E.glue i).mapH (cyclic_pair f g)).trans
        ((E.glue i).mapH_comp (insert p.flip) _).symm)
  have le : (B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2 ≤ markedImage hT r dots := by
    refine (E.glue_span i 2).trans (iSup_le fun a => ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, rfl⟩ := covers a hx
    exact (le_iSup (fun b => (Arc₀.homDeg hT (A b) (A b) 2).map (dots b)) a)
      (Submodule.mem_map_of_mem hv)
  let v := fun x : Matching.OuterMark i.pairs => orientedClass r dots x.val.1 x.val.2
  have : Module.Finite k (Submodule.span k (Set.range v)) :=
    Module.Finite.span_of_finite k (Set.finite_range _)
  have bound := le.trans (markedImage_le_outer hT r dots bal)
  let := Fintype.ofFinite (Matching.OuterMark i.pairs)
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion bound)
    (Submodule.inclusion_injective bound), (Submodule.finrank_mono bound).trans
      ((finrank_range_le_card v).trans (by
        simpa only [Nat.card_eq_fintype_card] using Matching.card_outerMark_le i.pairs))⟩

/-- One marked matching functor into the signed disk transports both orders of
each restorative saddle. Quasi-isomorphism on the diagonal Homs suffices for
coverage; the off-diagonal saddle images are the actual chain maps of this
functor. No comparison on Hochschild chains is required (X 4454–4464). -/
theorem bound_of_matching_functor (F : DGCat.DGFunctor D J) (webs : F.obj = W)
    (diagonal : ∀ a, (F.map a a).QuasiIso) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        TauCeti.halfCount (2 * i.pairs) 2 := by
  obtain ⟨obj, maps, unit, comp⟩ := F
  change obj = W at webs
  subst obj
  let read (a : Matching i.pairs) := (maps a a).mapH.comp (((D).Hom a a).clsMap rfl)
  apply E.bound_of_placed_saddles hT i r read
  · intro a x hx
    obtain ⟨y, hy⟩ := ((diagonal a).hdegEquiv 0 2).surjective ⟨x, hx⟩
    obtain ⟨v, hv⟩ := (Arc₀.homDegEquivHdeg hT (A a) (A a) 2).surjective y
    exact ⟨v.val, v.property,
      congrArg Subtype.val ((congrArg ((diagonal a).hdegEquiv 0 2) hv).trans hy)⟩
  · intro a p
    let b := p.flip
    have perm : (A b).perm⁻¹ * (A a).perm = Equiv.swap (a.evenFoot p.outer) (a.evenFoot p.inner) :=
      (Matching.toArc_perm a b pig k r).trans p.evenPerm_flip
    have rev : (A a).perm⁻¹ * (A b).perm =
        Equiv.swap (a.evenFoot p.outer) (a.evenFoot p.inner) := by
      simpa using congrArg Inv.inv perm
    let saddle (x y : Matching i.pairs) (h : Arc₀.degree (A x) (A y) ∅ = 1) :
        Trace.DiskArrow (C := J) (W x) (W y) 1 :=
      let f := Arc₀.dotted₀ hT (A x) (A y) ∅
      let deg : f ∈ Arc₀.homDeg hT (A x) (A y) 1 := Submodule.subset_span ⟨⟨∅, h⟩, rfl⟩
      ⟨(maps x y).f f, (maps x y).deg_le 0 1 deg, (maps x y).map_closed rfl⟩
    refine ⟨saddle a b (Arc₀.degree_empty_of_swap perm p.evenFoot_ne),
      saddle b a (Arc₀.degree_empty_of_swap rev p.evenFoot_ne), ?_, ?_⟩
    · exact ((maps a a).mapH_cls _ rfl).trans (((J).Hom _ _).cls_congr _ _
        (comp a b a (Arc₀.dotted₀ hT (A a) (A b) ∅) (Arc₀.dotted₀ hT (A b) (A a) ∅)))
    · exact ((maps b b).mapH_cls _ rfl).trans (((J).Hom _ _).cls_congr _ _
        (comp b a b (Arc₀.dotted₀ hT (A b) (A a) ∅) (Arc₀.dotted₀ hT (A a) (A b) ∅)))

end ExoticS4.SignedPowerExcision
