module

public import ExoticS4.Paper.MarkedDotCoefficient
public import ExoticS4.Lib.Annular.CharacterShiftReading
public import ExoticS4.Lib.Gl2.BrundanStroppel.DiagonalProduct

/-!
# Rounded dot placement and reading for the weight-one adjoint inclusion

On the one-arc disk `T.disk 1`, `hom_rank` provides a canonical nonzero dot
class in `H^{0, 2}`, and `MarkedMeridionalCut.exists_ball` realizes it as an
actual rounded labelled ball (`roundedDotBall`). Closing this ball into the
balanced two-strand annular Hom `Hom(core [true, false], core [])` via the
marked excision builds a concrete `SeamVolume.DiskCut` (`roundedDotCut`).

On `matchingDisk hT Matching.oneArc`, commutativity of `k[X]/(X²)` makes any
linear functional a graded trace functional (`Strict.Trace.descendTraceFunctional`),
proving unconditionally that the one-arc dot survives in the Hochschild cocenter
(`oneArcTraceDot_ne_zero`). Placing `roundedDotCut` via the bigraded shift
identification `twoStrandArrowEquiv` and invoking `DefectRealization.mono_of_disk_reading`
yields the monic adjoint inclusion for the actual signed dot cylinder
(X 4454–4464, 4721–4745).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat DirectSum TensorProduct

variable {k : Type} [Field k] {C : DGCat k}

open Classical in
/-- Length-zero evaluation of a family of linear functionals on
`Trace.Chains (Bimodule.diagonal C)`. -/
def evalLengthZero (tr : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k) :
    Chains (Bimodule.diagonal C) →ₗ[k] k :=
  DirectSum.toModule k ℕ k fun n => match n with
    | 0 => DirectSum.toModule k C.Obj k tr
    | _ + 1 => 0

open Classical in
theorem evalLengthZero_incl_zero (tr : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k)
    (x : Layer (Bimodule.diagonal C) 0) :
    evalLengthZero tr (GComplex.sumIncl (layerComplex (Bimodule.diagonal C)) 0 x) =
      DirectSum.toModule k C.Obj k tr x :=
  (congrArg (evalLengthZero tr)
    (lof_dec_irrel _ instDecidableEqNat 0 x)).trans (DirectSum.toModule_lof k 0 x)

theorem evalLengthZero_incl_succ (tr : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k)
    (n : ℕ) (x : Layer (Bimodule.diagonal C) (n + 1)) :
    evalLengthZero tr (GComplex.sumIncl (layerComplex (Bimodule.diagonal C)) (n + 1) x) = 0 :=
  (congrArg (evalLengthZero tr)
    (lof_dec_irrel _ instDecidableEqNat (n + 1) x)).trans (DirectSum.toModule_lof k (n + 1) x)

theorem evalLengthZero_insertZero (tr : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k)
    (a : C.Obj) (x : (C.Hom a a).V) :
    evalLengthZero tr (insertZero (Bimodule.diagonal C) a x) = tr a x := by
  classical
  have h₀ : evalLengthZero tr (insertZero (Bimodule.diagonal C) a x) =
      DirectSum.toModule k C.Obj k tr
        (DirectSum.lof k C.Obj (fun b => Tail (Bimodule.diagonal C) b 0 b) a x) :=
    (congrArg (evalLengthZero tr) (insertZero_eq_sumIncl (Bimodule.diagonal C) a x)).trans
      (evalLengthZero_incl_zero tr
        (DirectSum.lof k C.Obj (fun b => Tail (Bimodule.diagonal C) b 0 b) a x))
  exact h₀.trans (DirectSum.toModule_lof k (M := fun b => Tail (Bimodule.diagonal C) b 0 b) a x)

/-- A graded trace functional on `C` (killing internal coboundaries and graded
commutators) descends to a linear functional on total Hochschild cohomology
`(Trace.complex (Bimodule.diagonal C)).H` (X 4731–4734). -/
def descendTraceFunctional (tr : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k)
    (tr_d : ∀ c x, tr c ((C.Hom c c).d x) = 0)
    (tr_comm : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : (C.Hom b a).V} {x : (C.Hom a b).V},
      f ∈ (C.Hom b a).deg h₁ q₁ → x ∈ (C.Hom a b).deg h₂ q₂ →
        tr a (C.compL a b a f x) = (Int.negOnePow (h₁ * h₂) : ℤ) • tr b (C.compL b a b x f)) :
    (complex (Bimodule.diagonal C)).H →ₗ[k] k := by
  let Δ := Bimodule.diagonal C
  have hkill : evalLengthZero tr ∘ₗ (complex Δ).d = 0 := by
    refine LinearMap.ext ((normalize_surjective Δ).forall.2 fun z => ?_)
    suffices hraw : evalLengthZero tr ∘ₗ normalize Δ ∘ₗ (rawComplex Δ).d = 0 by
      have hz : evalLengthZero tr (normalize Δ ((rawComplex Δ).d z)) = 0 :=
        LinearMap.congr_fun hraw z
      exact (congrArg (evalLengthZero tr) ((normalizeChainHom Δ).comm_apply z).symm).trans hz
    refine GComplex.sum_ext fun n x => ?_
    rcases n with _ | _ | n
    · have h0 : evalLengthZero tr ∘ₗ normalize Δ ∘ₗ (rawComplex Δ).d ∘ₗ
          GComplex.sumIncl (rawLayerComplex Δ) 0 = 0 := by
        refine GComplex.sum_ext fun a y => ?_
        let zay : RawChains Δ :=
          GComplex.sumIncl (rawLayerComplex Δ) 0
            (GComplex.sumIncl (fun b => barT (Δ.left b) 0 b) a y)
        have hdz : (rawComplex Δ).d zay =
            GComplex.sumIncl (rawLayerComplex Δ) 0
              (GComplex.sumIncl (fun b => barT (Δ.left b) 0 b) a ((Δ.obj a a).d y)) :=
          ((congrArg ((rawInternalComplex Δ).d zay + ·) (rawBoundary_incl_zero Δ _)).trans
            (add_zero ((rawInternalComplex Δ).d zay))).trans
            ((GComplex.sum_d_incl (rawLayerComplex Δ) 0 _).trans
              (congrArg (GComplex.sumIncl (rawLayerComplex Δ) 0)
                (GComplex.sum_d_incl (fun b => barT (Δ.left b) 0 b) a y)))
        have hn₁ : normalize Δ (GComplex.sumIncl (rawLayerComplex Δ) 0
            (GComplex.sumIncl (fun b => barT (Δ.left b) 0 b) a ((Δ.obj a a).d y))) =
            insertZero Δ a ((Δ.obj a a).d y) :=
          (normalize_incl Δ 0 _).trans
            ((congrArg (GComplex.sumIncl (layerComplex Δ) 0)
              (normalizeLayer_incl Δ 0 a ((Δ.obj a a).d y))).trans
              (insertZero_eq_sumIncl Δ a ((Δ.obj a a).d y)).symm)
        exact (congrArg (evalLengthZero tr) ((congrArg (normalize Δ) hdz).trans hn₁)).trans
          ((evalLengthZero_insertZero tr a _).trans (tr_d a y))
      exact LinearMap.congr_fun h0 x
    · have h1 : evalLengthZero tr ∘ₗ normalize Δ ∘ₗ (rawComplex Δ).d ∘ₗ
          GComplex.sumIncl (rawLayerComplex Δ) 1 = 0 := by
        refine (rawLayerComplex Δ 1).hom_ext fun h q _ hx => ?_
        refine (GComplex.sum_deg_le (S := LinearMap.eqLocus _ _) fun a u hu => ?_) hx
        refine (barStep_deg_le
          (S := (LinearMap.eqLocus _ _).comap
            (GComplex.sumIncl (fun a => barT (Δ.left a) 1 a) a))
          fun b h₁ q₁ f y hf hy => ?_) hu
        have h_int : evalLengthZero tr (normalize Δ ((rawInternalComplex Δ).d
            (GComplex.sumIncl (rawLayerComplex Δ) 1 (rawGen Δ 0 a b f y)))) = 0 :=
          (congrArg (evalLengthZero tr)
            ((congrArg (normalize Δ) (GComplex.sum_d_incl (rawLayerComplex Δ) 1 _)).trans
              (normalize_incl Δ 1 _))).trans (evalLengthZero_incl_succ tr 0 _)
        have h_bd : evalLengthZero tr (normalize Δ (rawBoundary Δ
            (GComplex.sumIncl (rawLayerComplex Δ) 1 (rawGen Δ 0 a b f y)))) = 0 := by
          have hn : normalize Δ (GComplex.sumIncl (rawLayerComplex Δ) 1 (rawGen Δ 0 a b f y)) =
              insertOne Δ a b f y :=
            (normalize_incl Δ 1 _).trans
              (congrArg (GComplex.sumIncl (layerComplex Δ) 1) (normalizeLayer_rawGen Δ 0 a b f y))
          refine (congrArg (evalLengthZero tr)
            ((boundary_normalize_apply Δ _).symm.trans
              ((congrArg (boundary Δ) hn).trans (boundary_insertOne Δ a b hf hy)))).trans ?_
          rw [map_sub, map_zsmul, evalLengthZero_insertZero, evalLengthZero_insertZero]
          exact sub_eq_zero.mpr (tr_comm a b hf hy)
        exact ((map_add (evalLengthZero tr ∘ₗ normalize Δ) _ _).trans
          (congrArg₂ (· + ·) h_int h_bd)).trans (add_zero 0)
      exact LinearMap.congr_fun h1 x
    · have h_int : evalLengthZero tr (normalize Δ ((rawInternalComplex Δ).d
          (GComplex.sumIncl (rawLayerComplex Δ) (n + 2) x))) = 0 :=
        (congrArg (evalLengthZero tr)
          ((congrArg (normalize Δ) (GComplex.sum_d_incl (rawLayerComplex Δ) (n + 2) x)).trans
            (normalize_incl Δ (n + 2) _))).trans (evalLengthZero_incl_succ tr (n + 1) _)
      have h_bd : evalLengthZero tr (normalize Δ (rawBoundary Δ
          (GComplex.sumIncl (rawLayerComplex Δ) (n + 2) x))) = 0 :=
        (congrArg (evalLengthZero tr)
          ((congrArg (normalize Δ) (rawBoundary_incl_succ Δ (n + 1) x)).trans
            (normalize_incl Δ (n + 1) _))).trans (evalLengthZero_incl_succ tr n _)
      exact ((map_add (evalLengthZero tr ∘ₗ normalize Δ) _ _).trans
        (congrArg₂ (· + ·) h_int h_bd)).trans (add_zero 0)
  refine Submodule.liftQ _ ((evalLengthZero tr).comp (complex Δ).cocycles.subtype) ?_
  rintro ⟨x, hx⟩ ⟨z, hz⟩
  have hzx : (complex Δ).d z = x := hz
  change evalLengthZero tr x = 0
  rw [← hzx]
  exact LinearMap.congr_fun hkill z

theorem descendTraceFunctional_insertZero (tr : ∀ c : C.Obj, (C.Hom c c).V →ₗ[k] k)
    (tr_d : ∀ c x, tr c ((C.Hom c c).d x) = 0)
    (tr_comm : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : (C.Hom b a).V} {x : (C.Hom a b).V},
      f ∈ (C.Hom b a).deg h₁ q₁ → x ∈ (C.Hom a b).deg h₂ q₂ →
        tr a (C.compL a b a f x) = (Int.negOnePow (h₁ * h₂) : ℤ) • tr b (C.compL b a b x f))
    (a : C.Obj) (x : (C.Hom a a).V) (hx : (C.Hom a a).d x = 0) :
    descendTraceFunctional tr tr_d tr_comm
      ((insertZeroHom (Bimodule.diagonal C) a).mapH ((C.Hom a a).cls x hx)) = tr a x := by
  erw [GComplex.Hom.mapH_cls]
  exact evalLengthZero_insertZero tr a x

end ExoticS4.Strict.Trace

namespace ExoticS4.Gl2.Annular

open CategoryTheory Strict Equiv

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Pigments R} (hT : Transcendental k pig.teeVal)

/-- Unconditional nonvanishing of the one-arc dot in the normalized Hochschild
cocenter `H^{0, 2}(Trace.complex (Bimodule.diagonal (matchingDisk hT Matching.oneArc)))`
(X 4731–4734). -/
theorem oneArcTraceDot_ne_zero :
    let D := matchingDisk hT Matching.oneArc
    let A := Matching.toArc pig k Matching.oneArc Matching.oneArc
    let dot : (D.Hom Matching.oneArc Matching.oneArc).V :=
      Arc₀.dot₀ A ⟨(0 : Fin 2), Even.zero⟩
    (Trace.insertZeroHom (Bimodule.diagonal D) Matching.oneArc).mapH
      ((D.Hom Matching.oneArc Matching.oneArc).cls dot rfl) ≠ 0 := by
  classical
  intro D A dot hzero
  let c₀ : Quotient (Perm.SameCycle.setoid (A.perm⁻¹ * A.perm)) :=
    Quotient.mk _ ⟨(0 : Fin 2), Even.zero⟩
  let coord : (D.Hom Matching.oneArc Matching.oneArc).V →ₗ[k] k :=
    (Arc₀.dotted₀Basis hT A A).coord {c₀}
  let tr : ∀ a : D.Obj, (D.Hom a a).V →ₗ[k] k := fun a => by
    rw [MarkedMeridionalCut.eq_oneArc a]
    exact coord
  have htr_comm : ∀ a b : D.Obj, ∀ {h₁ q₁ h₂ q₂ : ℤ} {f : (D.Hom b a).V} {x : (D.Hom a b).V},
      f ∈ (D.Hom b a).deg h₁ q₁ → x ∈ (D.Hom a b).deg h₂ q₂ →
        tr a (D.compL a b a f x) = (Int.negOnePow (h₁ * h₂) : ℤ) • tr b (D.compL b a b x f) := by
    intro a b h₁ q₁ h₂ q₂ f x hf hx
    cases MarkedMeridionalCut.eq_oneArc a
    cases MarkedMeridionalCut.eq_oneArc b
    by_cases hh₁ : h₁ = 0
    · subst hh₁
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
      change coord (D.compL Matching.oneArc Matching.oneArc Matching.oneArc f x) =
        coord (D.compL Matching.oneArc Matching.oneArc Matching.oneArc x f)
      apply congrArg coord
      let B := Arc₀.dotted₀Basis hT A A
      have heq : (D.compL Matching.oneArc Matching.oneArc Matching.oneArc).flip =
          D.compL Matching.oneArc Matching.oneArc Matching.oneArc :=
        B.ext fun S => B.ext fun U => by
          simp only [B, Arc₀.dotted₀Basis, Module.Basis.mk_apply]
          change Arc₀.dotted₀ hT A A S ≫ Arc₀.dotted₀ hT A A U =
            Arc₀.dotted₀ hT A A U ≫ Arc₀.dotted₀ hT A A S
          rw [Arc₀.dotted₀_end_comp, Arc₀.dotted₀_end_comp]
          simp only [disjoint_comm, Finset.union_comm]
      exact LinearMap.congr_fun (LinearMap.congr_fun heq x) f
    · have hbot : (D.Hom Matching.oneArc Matching.oneArc).deg h₁ q₁ = ⊥ := by
        change (if h₁ = 0 then Arc₀.homDeg hT A A q₁ else ⊥) = ⊥
        simp [hh₁]
      rw [hbot, Submodule.mem_bot] at hf
      subst hf
      simp only [map_zero, LinearMap.zero_apply, smul_zero]
  have heval := Trace.descendTraceFunctional_insertZero tr
    (fun a _ => map_zero (tr a)) htr_comm Matching.oneArc dot rfl
  rw [hzero, map_zero] at heval
  have hdot : dot = Arc₀.dotted₀Basis hT A A {c₀} := by
    rw [show Arc₀.dotted₀Basis hT A A {c₀} = Arc₀.dotted₀ hT A A {c₀} by
      simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]]
    simpa only [dotted_empty_id hT A, Category.id_comp, Finset.notMem_empty, ite_false,
      Finset.insert_empty] using Arc₀.dotted₀_comp_dot₀ hT A A ∅ ⟨(0 : Fin 2), Even.zero⟩
  have h1 : tr Matching.oneArc dot = 1 := by
    change coord dot = 1
    rw [hdot]
    change (Arc₀.dotted₀Basis hT A A).repr (Arc₀.dotted₀Basis hT A A {c₀}) {c₀} = 1
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero (h1.symm.trans heval.symm)

end ExoticS4.Gl2.Annular

namespace ExoticS4

open CategoryTheory DerivedCategory Pretriangulated Strict Annular

variable {k : Type} [Field k]

/-- The balanced two-strand cut index `[true, false] → []` with one matching pair
(X 4731–4734). -/
def balancedTwoCut : SignedCutIndex [true, false] [] := ⟨1, rfl, rfl⟩

/-- Canonical nonzero one-arc dot class in `H^{0, 2}(End(web oneArc))`,
guaranteed by `hom_rank 1 oneArc oneArc 2 = 1` (X 4731–4734). -/
def oneArcDot (G : DerivedGluingTheory k) :
    ↥(((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc) (G.gl2.web Matching.oneArc)).Hdeg 0 2) :=
  let hrank : Module.finrank k
      ↥(((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
        (G.gl2.web Matching.oneArc)).Hdeg 0 2) = 1 :=
    (G.gl2.hom_rank 1 Matching.oneArc Matching.oneArc 2).trans
      ((congrArg (arcRank 1 · 2) Matching.oneArc.circleCount_self).trans (by decide))
  letI := Module.nontrivial_of_finrank_eq_succ hrank
  (exists_ne (0 : ↥(((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
    (G.gl2.web Matching.oneArc)).Hdeg 0 2))).choose

theorem oneArcDot_ne_zero (G : DerivedGluingTheory k) : (oneArcDot G).val ≠ 0 := by
  let hrank : Module.finrank k
      ↥(((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
        (G.gl2.web Matching.oneArc)).Hdeg 0 2) = 1 :=
    (G.gl2.hom_rank 1 Matching.oneArc Matching.oneArc 2).trans
      ((congrArg (arcRank 1 · 2) Matching.oneArc.circleCount_self).trans (by decide))
  have := Module.nontrivial_of_finrank_eq_succ hrank
  intro h
  exact (exists_ne (0 : ↥(((G.gl2.disk 1).Hom (G.gl2.web Matching.oneArc)
    (G.gl2.web Matching.oneArc)).Hdeg 0 2))).choose_spec (Subtype.ext h)

/-- An actual labelled four-ball filling representing the one-arc dot after
rounding (F 1294–1302, X 4731–4734). -/
def roundedDotBall (G : DerivedGluingTheory k) :
    BallFilling G.lasagna.algebra.H
      (G.marking.evaluator.round Matching.oneArc Matching.oneArc) :=
  (MarkedMeridionalCut.exists_ball G Matching.oneArc Matching.oneArc (oneArcDot G).val).choose

theorem unbend_roundedDotBall (G : DerivedGluingTheory k) :
    MarkedMeridionalCut.unbend G Matching.oneArc Matching.oneArc (Skein.mk (roundedDotBall G)) =
      (oneArcDot G).val :=
  (MarkedMeridionalCut.exists_ball G Matching.oneArc Matching.oneArc (oneArcDot G).val).choose_spec

/-- The marked horizontal disk cut of the rounded one-arc dot, closing into the
balanced two-strand annular Hom via `p.excision.glue balancedTwoCut`
(X 4454–4464, 4731–4734). -/
def AnnularComparisonPlacement.roundedDotCut (p : AnnularComparisonPlacement k) :
    SeamVolume.DiskCut p.disk
      (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).H where
  link := p.disk.marking.evaluator.round Matching.oneArc Matching.oneArc
  ball := roundedDotBall p.disk
  exterior :=
    (p.excision.glue balancedTwoCut).mapH ∘ₗ
      (Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
        (p.disk.gl2.web Matching.oneArc)).mapH ∘ₗ
      (p.disk.marking.evaluator.bend Matching.oneArc Matching.oneArc).symm.toLinearMap

theorem AnnularComparisonPlacement.roundedDotCut_ordinary (p : AnnularComparisonPlacement k) :
    p.roundedDotCut.ordinary =
      (p.excision.glue balancedTwoCut).mapH
        ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
          (p.disk.gl2.web Matching.oneArc)).mapH (oneArcDot p.disk).val) := by
  change (p.excision.glue balancedTwoCut).mapH
    ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
      (p.disk.gl2.web Matching.oneArc)).mapH
      ((p.disk.marking.evaluator.bend Matching.oneArc Matching.oneArc).symm
        (p.disk.marking.label _ (p.disk.lasagna.algebra.ev (roundedDotBall p.disk))))) = _
  have hunb : (p.disk.marking.evaluator.bend Matching.oneArc Matching.oneArc).symm
      (p.disk.marking.label _ (p.disk.lasagna.algebra.ev (roundedDotBall p.disk))) =
      (oneArcDot p.disk).val := by
    rw [← Skein.ballEquiv_mk (roundedDotBall p.disk)]
    exact unbend_roundedDotBall p.disk
  rw [hunb]

theorem AnnularComparisonPlacement.roundedDotCut_mem_Hdeg (p : AnnularComparisonPlacement k) :
    p.roundedDotCut.ordinary ∈
      (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).Hdeg 0 2 := by
  rw [p.roundedDotCut_ordinary]
  obtain ⟨x, dx, hx, hcx⟩ :=
    ((p.disk.gl2.disk 1).Hom _ _).exists_cls_of_mem_Hdeg (oneArcDot p.disk).property
  rw [← hcx]
  have h1 : (Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
      (p.disk.gl2.web Matching.oneArc)).mapH
      (((Bimodule.diagonal (p.disk.gl2.disk 1)).obj (p.disk.gl2.web Matching.oneArc)
        (p.disk.gl2.web Matching.oneArc)).cls x dx) =
      (Trace.complex (Bimodule.diagonal (p.disk.gl2.disk 1))).cls
        ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
          (p.disk.gl2.web Matching.oneArc)).f x)
        ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
          (p.disk.gl2.web Matching.oneArc)).map_closed dx) :=
    GComplex.Hom.mapH_cls _ x dx
  change (p.excision.glue balancedTwoCut).mapH
    ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
      (p.disk.gl2.web Matching.oneArc)).mapH
      (((Bimodule.diagonal (p.disk.gl2.disk 1)).obj (p.disk.gl2.web Matching.oneArc)
        (p.disk.gl2.web Matching.oneArc)).cls x dx)) ∈ _
  rw [h1]
  change (p.excision.glue balancedTwoCut).mapH
    ((balancedTwoCut.chains p.disk.gl2).cls _ _) ∈ _
  rw [GComplex.Hom.mapH_cls]
  exact (p.base.Ann.Hom _ _).cls_mem_Hdeg _
    ((p.excision.glue balancedTwoCut).deg_le 0 2
      ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
        (p.disk.gl2.web Matching.oneArc)).deg_le 0 2 hx))

/-- Canonical equivalence between arrows from a realized two-strand test
`D.L.obj test ≅ core[true, false]⟨0, -2⟩` to the empty core and `H^{0, 2}` of
the balanced two-strand annular Hom (X 4731–4734). -/
def AnnularComparisonPlacement.twoStrandArrowEquiv (p : AnnularComparisonPlacement k)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2)) :
    (p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ⟶
      p.base.Ann.derivedRepresentable (p.base.core [])) ≃
      ↥((p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).Hdeg 0 2) :=
  (real.homCongr (Iso.refl _)).trans
    ((p.base.Ann.derivedBidegShiftHomEquiv (p.base.core [true, false])
      (p.base.Ann.coyoneda (p.base.core [])) 0 (-2)).trans
      (Equiv.cast (by simp)))

/-- Place an arbitrary balanced two-strand annular Hom class on the realized
two-strand test by projecting to bidegree `(0, 2)` and applying
`twoStrandArrowEquiv.symm` (X 4731–4734). -/
def AnnularComparisonPlacement.placeRoundedDot (p : AnnularComparisonPlacement k)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2))
    (u : (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).H) :
    p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ⟶
      p.base.Ann.derivedRepresentable (p.base.core []) :=
  (p.twoStrandArrowEquiv V finite real).symm
    ⟨(p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).HProj (0, 2) u,
      (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).HProj_mem (0, 2) u⟩

/-- **Rounded dot adjoint inclusion**: placing the actual marked horizontal
disk cut `p.roundedDotCut` on the realized two-strand test and reading it via a
trace functional detecting the one-arc dot in `Trace(T.disk 1)` invokes
`DefectRealization.mono_of_disk_reading` and yields the monic adjoint inclusion
for the signed dot cylinder (X 4454–4464, 4721–4745). -/
theorem AnnularComparisonPlacement.mono_of_roundedDot (p : AnnularComparisonPlacement k)
    {M : DerivedCategory p.defect.coordinates.Rep} [M.IsGE 2]
    {j : p.defect.defect ⟶ M} {boundary : M ⟶ p.defect.coordinates.unit⟦(1 : ℤ)⟧}
    (triangle : Triangle.mk p.defect.defectUnit j boundary ∈ distTriang _)
    (V : p.defect.coordinates.Rep) (finite : Module.Finite k V)
    {scalar adj : p.defect.coordinates.Rep} [Simple adj] (split : V ≅ scalar ⊞ adj)
    (empty : Subsingleton (scalar ⟶ (homologyFunctor _ 2).obj M))
    (real : p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ≅
      p.base.Ann.bidegShiftedRepresentable (p.base.core [true, false]) 0 (-2))
    (classical_zero : ∀ g : (p.defect.coordinates.finiteSingle V finite 2).obj ⟶
      p.defect.coordinates.unit,
      p.defect.unitComparison (p.defect.coordinates.finiteSingle V finite 2) g =
        (p.twoStrandArrowEquiv V finite real).symm 0)
    (readTrace : (Trace.complex (Bimodule.diagonal (p.disk.gl2.disk 1))).H →ₗ[k] k)
    (detectsDot : readTrace
      ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
        (p.disk.gl2.web Matching.oneArc)).mapH (oneArcDot p.disk).val) ≠ 0) :
    let dot := p.defect.markedCoefficient j V finite
      (p.placeRoundedDot V finite real p.roundedDotCut.signed)
    let inc := Limits.biprod.inr ≫ split.inv ≫ dot
    Mono inc ∧ split.hom ≫ Limits.biprod.snd ≫ inc = dot := by
  let eGlue := LinearEquiv.ofBijective (p.excision.glue balancedTwoCut).mapH
    (p.excision.glue_quasiIso balancedTwoCut)
  let read : (p.defect.L.obj (p.defect.coordinates.finiteSingle V finite 2) ⟶
      p.base.Ann.derivedRepresentable (p.base.core [])) → k :=
    fun f => readTrace (eGlue.symm ((p.twoStrandArrowEquiv V finite real f).val))
  refine p.defect.mono_of_disk_reading j V finite triangle split empty
    p.roundedDotCut (p.placeRoundedDot V finite real) read ?_ ?_
  · intro g
    dsimp only [read]
    rw [classical_zero g, Equiv.apply_symm_apply]
    change readTrace (eGlue.symm 0) = 0
    rw [eGlue.symm.map_zero, readTrace.map_zero]
  · dsimp only [read, placeRoundedDot]
    rw [Equiv.apply_symm_apply]
    have hproj : (p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).HProj (0, 2)
        p.roundedDotCut.ordinary = p.roundedDotCut.ordinary := by
      obtain ⟨y, dy, hy, hcy⟩ :=
        (p.base.Ann.Hom _ _).exists_cls_of_mem_Hdeg p.roundedDotCut_mem_Hdeg
      rw [← hcy, GComplex.HProj_cls]
      exact (p.base.Ann.Hom _ _).cls_congr _ _
        ((p.base.Ann.Hom _ _).proj_of_mem (0, 2) hy)
    change readTrace (eGlue.symm
      ((p.base.Ann.Hom (p.base.core [true, false]) (p.base.core [])).HProj (0, 2)
        p.roundedDotCut.ordinary)) ≠ 0
    rw [hproj, p.roundedDotCut_ordinary]
    have hsymm : eGlue.symm ((p.excision.glue balancedTwoCut).mapH
        ((Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
          (p.disk.gl2.web Matching.oneArc)).mapH (oneArcDot p.disk).val)) =
        (Trace.insertZeroHom (Bimodule.diagonal (p.disk.gl2.disk 1))
          (p.disk.gl2.web Matching.oneArc)).mapH (oneArcDot p.disk).val :=
      eGlue.symm_apply_apply _
    rw [hsymm]
    exact detectsDot

end ExoticS4
