module

public import ExoticS4.Paper.Page
public import ExoticS4.Lib.Homological.DGCat.TranslatedBar

/-! # The marked collar test for the translation of (13.1) -/

@[expose] public section

namespace ExoticS4.PageEstimate

open DGCat GComplex Strict

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  (P : PageEstimate M)

/-- The collar at an incident b-slot, read at the lower target of (13.1)
through the actual fork (X l.7972–7999). The indices include slot (1|4). -/
abbrev localizedForkCollar (j : Fin 2) :=
  (P.forkSlot j).comp P.lower

/-- Restrict the nonzero scalar class of the polygon module along the lower
path. This supplies a nonzero unit at the marked collar without using the
sector of the empty filling (X l.6380–6383, l.7986–8000). -/
theorem localizedForkUnit_ne_zero (j : Fin 2) :
    let a := (P.localizedForkCollar j).obj (M.slotVacuum (incidentSlots j))
    (P.R3f.Hom a a).cls (P.R3f.id a) (P.R3f.id_closed a) ≠ 0 := by
  let e := incidentSlots j
  let a := (P.localizedForkCollar j).obj (M.slotVacuum e)
  have ha : P.omit3f.obj a = M.ptf := calc
    _ = P.omit3f.obj (P.loc3.obj ((P.ordinarySlot e).obj (M.slotVacuum e))) :=
      congrArg (fun F : (S.slotAlg e).DGFunctor P.R3f =>
        P.omit3f.obj (F.obj (M.slotVacuum e))) (P.fork_slot_lower j)
    _ = M.ptf := by rw [P.ordinarySlot_pt, P.loc3_pt, P.lower_pt]
  change (P.R3f.Hom a a).cls (P.R3f.id a) (P.R3f.id_closed a) ≠ 0
  intro hzero
  have hRf : (M.Rf.Hom (P.omit3f.obj a) (P.omit3f.obj a)).cls
      (M.Rf.id (P.omit3f.obj a)) (M.Rf.id_closed (P.omit3f.obj a)) = 0 :=
    (((P.omit3f.map a a).mapH_cls _ (P.R3f.id_closed a)).trans
      (GComplex.cls_congr _ _ _ (P.omit3f.map_id a))).symm.trans
      ((congrArg (P.omit3f.map a a).mapH hzero).trans (map_zero _))
  have hunit : (M.Rf.Hom M.ptf M.ptf).cls (M.Rf.id M.ptf) (M.Rf.id_closed M.ptf) = 0 :=
    ha ▸ hRf
  have hscalar : M.scal 1 = 0 := calc
    _ = (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal 1)
        ((M.Rf.Hom M.ptf M.ptf).cls (M.Rf.id M.ptf) (M.Rf.id_closed M.ptf)) :=
      (M.Nf.cohomology.actR_id M.ptf (M.scal 1)).symm.trans
        ((M.Nf.act M.ptf M.ptf).cohomologyTensor_tmul _ _)
    _ = _ := by rw [hunit, map_zero]
  exact one_ne_zero (M.thm_10_6_injective (hscalar.trans (map_zero M.scal).symm))

/-- The placed first jet at the marked collar cannot bound on the endomorphism
complex of a nonzero unit. Use the quasi-isomorphism of the actual shifted
transition (X l.8003–8014). -/
theorem localizedForkFirstJet_not_boundary (j : Fin 2) :
    let e := incidentSlots j
    let b := M.slotVacuum e
    let F := P.localizedForkCollar j
    ¬ ∃ v, (P.R3f.Hom (F.obj b) (F.obj b)).d v =
      (F.map b b).f ((M.slotFirstJet e).cycle b) := by
  let e := incidentSlots j
  let b := M.slotVacuum e
  let F := P.localizedForkCollar j
  let a := F.obj b
  let H := P.R3f.Hom a a
  let next := (M.slotFirstJet e).placedNext F b a 0
  have hn : next.QuasiIso := by
    exact (congrArg
      (fun f : (S.slotAlg e).DGFunctor P.R3f =>
        ((M.slotFirstJet e).placedNext f b a 0).QuasiIso) (P.fork_slot_lower j)).mpr
      (P.invertedSlotJets e a)
  have hj : next.f (P.R3f.id a) = (F.map b b).f ((M.slotFirstJet e).cycle b) :=
    P.R3f.compL_id a a _
  change ¬ ∃ v, H.d v = (F.map b b).f ((M.slotFirstJet e).cycle b)
  intro ⟨v, hv⟩
  have hd : (Handles.jetStage H 1).cls (next.f (P.R3f.id a))
      (next.map_closed (P.R3f.id_closed a)) = 0 :=
    ((Handles.jetStage H 1).cls_eq_zero_iff_exists _ _).2 ⟨v, hv.trans hj.symm⟩
  have hh : next.mapH ((Handles.jetStage H 0).cls (P.R3f.id a) (P.R3f.id_closed a)) =
      next.mapH 0 :=
    (next.mapH_cls _ _).trans (hd.trans (map_zero next.mapH).symm)
  exact P.localizedForkUnit_ne_zero j (hn.1 hh)

/-- On this marked placement the discrepancy from translating only the collar
letter (t₀) is the nonboundary `ηt₁`. Both its first and its second
coordinates are taken in the same extended Hom. This tests the unit input to
either of the two bar faces (X l.5467–5469, l.7997–8014). -/
theorem localizedFork_trace_discrepancy (j : Fin 2)
    (t₀ : ((S.slotAlg (incidentSlots j)).Hom
      (M.slotVacuum (incidentSlots j)) (M.slotVacuum (incidentSlots j))).V) :
    let e := incidentSlots j
    let b := M.slotVacuum e
    let F := P.localizedForkCollar j
    let H := P.R3f.Hom (F.obj b) (F.obj b)
    ¬ ∃ z : H.dualNumbers.V, H.dualNumbers.d z =
      (F.dualNumbers.map b b).f (t₀, (M.slotFirstJet e).cycle b) -
        (F.dualNumbers.map b b).f (t₀, 0) := by
  let e := incidentSlots j
  let b := M.slotVacuum e
  let F := P.localizedForkCollar j
  let H := P.R3f.Hom (F.obj b) (F.obj b)
  dsimp only
  intro ⟨z, hz⟩
  have h := congrArg (fun y : H.dualNumbers.V => y.2) hz
  change H.d z.2 = (F.map b b).f ((M.slotFirstJet e).cycle b) - (F.map b b).f 0 at h
  exact P.localizedForkFirstJet_not_boundary j ⟨z.2, h.trans (by rw [map_zero, sub_zero])⟩

/-- On the restricted diagonal at the marked vacuum the two collar action
readings evaluate on the unit by the same placed map (X l.7997–8001).
Together with the trace discrepancy this tests both faces on the actual fork. -/
theorem localizedFork_collar_actions (j : Fin 2)
    (s : let e := incidentSlots j
      let b := M.slotVacuum e
      ((S.slotAlg e).Hom b b).dualNumbers.V) :
    let b := M.slotVacuum (incidentSlots j)
    let F := (P.localizedForkCollar j).dualNumbers
    let a := F.obj b
    let u := P.R3f.dualNumbers.id a
    (F.restrictedDiagonal.left b).actL b b s u = (F.map b b).f s ∧
      (F.restrictedDiagonal.right b).actR b b u s = (F.map b b).f s := by
  exact ((P.localizedForkCollar j).dualNumbers).restrictedDiagonal_unit_actions
    (M.slotVacuum (incidentSlots j)) s

end ExoticS4.PageEstimate
