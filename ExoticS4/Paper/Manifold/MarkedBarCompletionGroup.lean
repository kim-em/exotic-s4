import ExoticS4.Paper.Manifold.BarSelfTransport
import ExoticS4.Paper.Manifold.MarkedBarCompletion
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# Based cuffs under outward bar completion

Collapsing the outward height retracts the completed bar onto its original compact
piece. The resulting fundamental-group comparison takes each compact based cuff
to the same cuff in the zero slice of the completion (X l.618–632, 857–898).
-/

open Set TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold unitInterval

namespace ExoticS4.KnotBar.CompactBarCompletion

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Forget the outward height, keeping the original point in the compact bar. -/
def projectCore : C(Space M, M) :=
  ⟨fun q ↦ q.val.1, continuous_fst.comp continuous_subtypeVal⟩

@[simp] theorem projectCore_includeCore (p : M) : projectCore (includeCore M p) = p := rfl

private def retractTrack : C(I × Space M, Space M) := by
  let F : C(I × Space M, M × ℝ) :=
    ⟨fun q ↦ (q.2.val.1, (q.1 : ℝ) * q.2.val.2),
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
        ((continuous_subtypeVal.comp continuous_fst).mul
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)))⟩
  exact ⟨fun q ↦ ⟨F q, mul_nonneg q.1.2.1 q.2.2.1,
    q.2.2.2.imp_left (fun ht ↦ by change (q.1 : ℝ) * q.2.val.2 = 0; rw [ht, mul_zero])⟩,
    F.continuous.subtype_mk _⟩

/-- The outward cylinder retracts to its zero height, fixing the compact core throughout. -/
def coreRetraction :
    ((includeCore M).comp projectCore).HomotopyRel (ContinuousMap.id (Space M))
      (range (includeCore M)) where
  toContinuousMap := retractTrack
  map_zero_left p := Subtype.ext (Prod.ext rfl (zero_mul _))
  map_one_left p := Subtype.ext (Prod.ext rfl (one_mul _))
  prop' t := by
    rintro _ ⟨p, rfl⟩
    exact Subtype.ext (Prod.ext rfl (mul_zero _))

/-- Including the original compact bar in its completion is a homotopy equivalence. -/
def coreHomotopyEquiv : ContinuousMap.HomotopyEquiv M (Space M) where
  toFun := includeCore M
  invFun := projectCore
  left_inv := by
    change (ContinuousMap.id M).Homotopic (ContinuousMap.id M)
    exact .refl _
  right_inv := ⟨coreRetraction.toHomotopy⟩

/-- Including the original compact bar induces the based group isomorphism in path order. -/
def corePathGroupEquiv (base : M) : PathGroup M base ≃* PathGroup (Space M) (includeCore M base) :=
  (MulEquiv.ofBijective _ (coreHomotopyEquiv.fundamentalGroup_map_bijective base)).op

@[simp] theorem corePathGroupEquiv_pathClass (base : M) (p : Path base base) :
    corePathGroupEquiv base (pathClass p) = pathClass (p.map (includeCore M).continuous) :=
  PathGroup.map_pathClass (includeCore M) p

variable [IsManifold (𝓡∂ 3) ∞ M]
  [Nonempty ↥((𝓡∂ 3).boundary M)] [Nonempty ↥((𝓡∂ 3).interior M)]
variable (c : SmoothCollar 2 ∞ M) {B : GenusTwoMarking}
variable (mark : B.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ ↥((𝓡∂ 3).boundary M))
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (o : TauCeti.Manifold.Orientation (𝓡∂ 3) M (Fin 3))
  (base : M) (tails : ∀ i : Fin 3, Path base (mark (B.cuff i 1)).val)

/-- The oriented compact cuff based by the specified path inside the original bar. -/
def coreBasedCuff (i : Fin 3) : Path base base :=
  basedLoop (tails i) ((Circle.expLoop.map (B.cuff i).continuous).map
    (continuous_subtypeVal.comp mark.continuous))

/-- Complete a compact marked bar using the original basing paths in its compact core. -/
def collaredEndFromCore : CollaredGenusTwoEnd :=
  collaredEnd c mark o (includeCore M base) fun i ↦
    ((tails i).map (includeCore M).continuous).cast rfl (markedCollar_zero c mark _)

/-- The original cuff classes become the actual based collar classes in the completed bar. -/
theorem corePathGroupEquiv_cuffClass (i : Fin 3) :
    corePathGroupEquiv base (pathClass (coreBasedCuff mark base tails i)) =
      (collaredEndFromCore c mark o base tails).cuffClass i := by
  rw [corePathGroupEquiv_pathClass]
  apply congrArg pathClass
  let H := collaredEndFromCore c mark o base tails
  let e := markedCollar_zero c mark (B.cuff i 1)
  let τ := (tails i).map (includeCore M).continuous
  let γ := (((Circle.expLoop.map (B.cuff i).continuous).map
    (continuous_subtypeVal.comp mark.continuous)).map (includeCore M).continuous)
  have htail : H.tail i = τ.cast rfl e := rfl
  have hcuff : H.cuffLoop i = γ.cast e e := by
    ext t
    exact markedCollar_zero c mark (B.cuff i (Circle.expLoop t))
  have hmap : (coreBasedCuff mark base tails i).map (includeCore M).continuous =
      (τ.trans γ).trans τ.symm := by
    rw [coreBasedCuff, basedLoop, Path.map_trans, Path.map_trans]
    rfl
  have hcast : (τ.trans γ).trans τ.symm =
      ((τ.cast rfl e).trans (γ.cast e e)).trans (τ.cast rfl e).symm := by
    rw [← Path.cast_symm, ← Path.cast_trans, ← Path.cast_trans, Path.cast_rfl_rfl]
  have hbased : H.basedCuff i =
      ((τ.cast rfl e).trans (γ.cast e e)).trans (τ.cast rfl e).symm := by
    rw [CollaredGenusTwoEnd.basedCuff, htail, hcuff]
    rfl
  exact hmap.trans (hcast.trans hbased.symm)

/-- A compact marked group calculation gives the corresponding completed knot bar.
Both self-meridian equalities are transported through the based inclusion. -/
def knotBarPieceFromCore {G : Type} [Group G] (meridian : G)
    (meridian_normal : Subgroup.normalClosure {meridian} = ⊤)
    (comparison : PathGroup M base ≃* Pi1.KnotBarGroup G meridian)
    (selfA : comparison (pathClass (coreBasedCuff mark base tails 0)) =
      QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2))))
    (selfB : comparison (pathClass (coreBasedCuff mark base tails 1)) =
      QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (1 : Fin 2)))) : KnotBarPiece where
  space := collaredEndFromCore c mark o base tails
  knotGroup := G
  meridian := meridian
  meridian_normal := meridian_normal
  groupEquiv := (corePathGroupEquiv base).symm.trans comparison
  selfA_eq := by
    change comparison ((corePathGroupEquiv base).symm
      ((collaredEndFromCore c mark o base tails).cuffClass 0)) = _
    rw [← corePathGroupEquiv_cuffClass, MulEquiv.symm_apply_apply]
    exact selfA
  selfB_eq := by
    change comparison ((corePathGroupEquiv base).symm
      ((collaredEndFromCore c mark o base tails).cuffClass 1)) = _
    rw [← corePathGroupEquiv_cuffClass, MulEquiv.symm_apply_apply]
    exact selfB

end

end ExoticS4.KnotBar.CompactBarCompletion
