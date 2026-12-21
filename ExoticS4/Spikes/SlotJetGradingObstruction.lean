module

public import ExoticS4.Paper.Detection
public import ExoticS4.Lib.Homological.DGCat.OrderGraded
public import ExoticS4.Lib.Homological.RayReduction
public import ExoticS4.Paper.PageEstimate.ResidueModule

/-!
# The first-jet grading in the slot comparison

X 5458–5469 places the order-one squared-trace coefficient in the diagonal cohomology of the
slot algebra. X 6042–6063 and 8003–8014 use its homogeneous multiplication in the first-jet
localization. The current slot functor has a source concentrated in `(0,0)`.
-/

@[expose] public section

namespace ExoticS4.Spikes.SlotJetGradingObstruction

open DGCat GComplex GComplex.RayReduction Handles

variable {k : Type} [Field k]

/-- A strict map from the ungraded jet algebra forces the order-one bidegree at the image
of its only object to vanish (X 5458–5469). -/
theorem strict_jet_zero {A : Type} [Ring A] [Algebra k A]
    {D : DGCat k} (F : DGFunctor (DGCat.ofAlgebra A) D) (hs : F.IsStrict) :
    (D.Hom (F.obj ()) (F.obj ())).Hdeg (-2) 2 = ⊥ := by
  have ht : ((DGCat.ofAlgebra (k := k) A).yoneda ()).CohGE 0 :=
    fun _ => GComplex.ofModule_cohGE A
  have hb := (hs ()).2 _ ht
  have hc : (GComplex.cone (F.map () ())).CohGE 1 :=
    GComplex.CohGE.of_surjective (yonedaAug (F.rightCofiber ()) ())
      (yonedaAug_quasiIso _ _).2 hb
  exact Hdeg_target_eq_bot_of_cone (F.map () ())
    (GComplex.ofModule_Hdeg_eq_bot A (by decide)) (Hdeg_eq_bot_of_CohGE hc (by decide))

/-- If the first jet is a coboundary, surjectivity of the localized first-jet transition
makes the localized identity a coboundary as well (X 6042–6063, 8003–8014). -/
private theorem identity_boundary_of_inverted_jet_boundary {C D : DGCat k}
    (j : FirstJet C) (F : DGFunctor C D) (b : C.Obj)
    (hjet : ∃ u, (C.Hom b b).d u = j.cycle b)
    (hinv : (j.placedNext F b (F.obj b) 0).QuasiIso) :
    ∃ u, (D.Hom (F.obj b) (F.obj b)).d u = D.id (F.obj b) := by
  obtain ⟨u, hu⟩ := hjet
  obtain ⟨ξ, hξ⟩ := hinv.2
    ((jetStage (D.Hom (F.obj b) (F.obj b)) 1).cls (D.id (F.obj b)) (D.id_closed _))
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  have hmul : ∃ v, (jetStage (D.Hom (F.obj b) (F.obj b)) 1).d v =
      (j.placedNext F b (F.obj b) 0).f x := by
    refine ⟨D.compL (F.obj b) (F.obj b) (F.obj b) ((F.map b b).f u) x, ?_⟩
    change (D.Hom (F.obj b) (F.obj b)).d
        (D.compL (F.obj b) (F.obj b) (F.obj b) ((F.map b b).f u) x) =
      D.compL (F.obj b) (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) x
    rw [D.d_compL, ← (F.map b b).comm_apply, hu, show (D.Hom (F.obj b) (F.obj b)).d x = 0 from hx,
      map_zero, add_zero]
  exact ((jetStage (D.Hom (F.obj b) (F.obj b)) 1).cls_eq_zero_iff_exists _ _).mp
    (hξ.symm.trans (((j.placedNext F b (F.obj b) 0).mapH_cls x hx).trans
      (((jetStage (D.Hom (F.obj b) (F.obj b)) 1).cls_eq_zero_iff_exists _ _).mpr hmul)))

section Detection

variable [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}

/-- The strict jet comparison kills the first-jet class at the marked slot vacuum
when the unique source object maps to that vacuum (X 5458–5469). -/
theorem slot_first_jet_boundary (M : PolygonData S) (e : Fin 11)
    (hobj : (M.jetToSlot e).obj () = M.slotVacuum e) :
    let b := M.slotVacuum e
    ∃ u, ((S.slotAlg e).Hom b b).d u = (M.slotFirstJet e).cycle b :=
  let b := M.slotVacuum e
  let V := (S.slotAlg e).Hom b b
  have hvanish : V.Hdeg (-2) 2 = ⊥ :=
    Eq.mp (congrArg (fun a => ((S.slotAlg e).Hom a a).Hdeg (-2) 2 = ⊥) hobj)
      (strict_jet_zero _ (M.thm_8_5_1 e))
  have hmem := V.cls_mem_Hdeg ((M.slotFirstJet e).closed b) ((M.slotFirstJet e).degree b)
  (V.cls_eq_zero_iff_exists _ _).mp ((Submodule.mem_bot k).mp (hvanish ▸ hmem))

/-- Under the same object identification the identity of the final vacuum is a
coboundary (X 7624–7632, 7975–7981, 8003–8014). -/
theorem final_vacuum_identity_boundary {M : PolygonModule S} (P : PageEstimateData M) (e : Fin 11)
    (hobj : (M.jetToSlot e).obj () = M.slotVacuum e) :
    ∃ u, (M.Rf.Hom M.ptf M.ptf).d u = M.Rf.id M.ptf := by
  let F := (P.ordinarySlot e).comp P.loc3
  let b := M.slotVacuum e
  obtain ⟨u, hu⟩ := identity_boundary_of_inverted_jet_boundary (M.slotFirstJet e) F b
    (slot_first_jet_boundary M.toPolygonSectorData.toPolygonData e hobj)
    (P.invertedSlotJets e (F.obj b))
  have hp : P.omit3f.obj (F.obj b) = M.ptf :=
    (congrArg (P.omit3f.obj ∘ P.loc3.obj) (P.ordinarySlot_pt e)).trans
      ((congrArg P.omit3f.obj P.loc3_pt).trans P.lower_pt)
  exact hp ▸ ⟨(P.omit3f.map (F.obj b) (F.obj b)).f u,
    ((P.omit3f.map (F.obj b) (F.obj b)).comm_apply u).symm.trans
      ((congrArg (P.omit3f.map (F.obj b) (F.obj b)).f hu).trans (P.omit3f.map_id _))⟩

/-- The order-one coefficient of even one slot cannot have the intended vacuum object in
the current C10–C11 tuple. Theorem 10.6 gives a nonzero final vacuum coefficient
(X 6381–6383, 6445–6451). -/
theorem no_pageEstimateData_with_slot_vacuum {M : PolygonModule S} (P : PageEstimateData M)
    (e : Fin 11) (hobj : (M.jetToSlot e).obj () = M.slotVacuum e) : False := by
  obtain ⟨u, hu⟩ := final_vacuum_identity_boundary P e hobj
  have hN : (M.Nf.obj M.ptf).Acyclic :=
    acyclic_of_cycles_bound fun x hx =>
      ⟨M.Nf.actR M.ptf M.ptf ((M.Nf.obj M.ptf).sgn x) u, by
        simp only [M.Nf.d_actR, GComplex.d_sgn, hx, map_zero, neg_zero, LinearMap.zero_apply,
          zero_add, hu, M.Nf.actR_id, GComplex.sgn_sgn]⟩
  exact one_ne_zero (M.thm_10_6_injective ((hN (M.scal 1)).trans (map_zero M.scal).symm))

/-- The failed identification already occurs in the C10–C11 projections of
`DetectionSetup` (X 5458–5469, 8003–8014). -/
theorem no_detectionSetup_with_slot_vacuum (d : DetectionSetup G) (e : Fin 11)
    (hobj : (d.polygon.jetToSlot e).obj () = d.polygon.slotVacuum e) : False :=
  no_pageEstimateData_with_slot_vacuum d.page.toPageEstimateData e hobj

end Detection

section Polynomial

/-- The order grading of `k[t₁]`, with its single indeterminate of order one (X 5438, 5458–5469). -/
abbrev polynomialOrder (k : Type) [Field k] : ℤ → Submodule k (MvPolynomial Unit k) :=
  MvPolynomial.weightedHomogeneousSubmodule k (fun _ : Unit => (1 : ℤ))

/-- The decomposition of the jet polynomial ring into its weighted homogeneous pieces. -/
noncomputable local instance : GradedAlgebra (polynomialOrder k) :=
  MvPolynomial.weightedGradedAlgebra k (fun _ : Unit => (1 : ℤ))

/-- The one-object graded category of `k[t₁]`, used to test the slot comparison of X 5458–5469. -/
noncomputable abbrev polynomialJetCategory (k : Type) [Field k] : DGCat k :=
  ofOrderGradedAlgebra (polynomialOrder k)

/-- The identity ring map in the order-graded slot test (X 5458–5469). -/
noncomputable def polynomialJetIdentity :
    DGFunctor (polynomialJetCategory k) (polynomialJetCategory k) :=
  ofOrderGradedAlgHom (polynomialOrder k) (polynomialOrder k) (AlgHom.id k _) (fun _ _ hx => hx)

/-- The polynomial identity is strict on both sides (X 3804–3806, 5458). -/
theorem polynomialJetIdentity_strict : (polynomialJetIdentity (k := k)).IsStrict :=
  DGFunctor.IsStrict.of_isQuasiFullyFaithful fun _ _ =>
    (Hom.id _).quasiIso_of_bijective Function.bijective_id

/-- The graded polynomial identity acts as the identity on cohomology, including order one
in bidegree `(-2,2)` (X 5458–5469). -/
theorem polynomialJetIdentity_mapH (ξ : ((polynomialJetCategory k).Hom () ()).H) :
    ((polynomialJetIdentity (k := k)).map () ()).mapH ξ = ξ :=
  Hom.mapH_id _ ξ

/-- The class of the generator in `k[t₁]` survives the graded identity in the first-jet
bidegree (X 5458–5469). -/
theorem polynomialJetIdentity_firstJet :
    let V := (polynomialJetCategory k).Hom () ()
    let ξ := V.cls (MvPolynomial.X ()) rfl
    ξ ∈ V.Hdeg (-2) 2 ∧ ξ ≠ 0 ∧ ((polynomialJetIdentity (k := k)).map () ()).mapH ξ = ξ :=
  let V := (polynomialJetCategory k).Hom () ()
  have hdeg : MvPolynomial.X () ∈ V.deg (-2) 2 := by
    rw [show V.deg (-2) 2 = polynomialOrder k 1 from
      ofOrderGradedAlgebra_deg (polynomialOrder k) 1]
    exact MvPolynomial.isWeightedHomogeneous_X k (fun _ : Unit => (1 : ℤ)) ()
  ⟨V.cls_mem_Hdeg rfl hdeg, fun h =>
    let ⟨y, hy⟩ := (V.cls_eq_zero_iff_exists _ rfl).mp h
    MvPolynomial.X_ne_zero () hy.symm, polynomialJetIdentity_mapH _⟩

end Polynomial

#print axioms strict_jet_zero
#print axioms slot_first_jet_boundary
#print axioms final_vacuum_identity_boundary
#print axioms no_pageEstimateData_with_slot_vacuum
#print axioms no_detectionSetup_with_slot_vacuum
#print axioms polynomialJetIdentity_strict
#print axioms polynomialJetIdentity_firstJet

end ExoticS4.Spikes.SlotJetGradingObstruction
