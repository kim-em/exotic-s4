/-
Physical input-ball pieces of an actual filling (F l.582–598, 698–713).
-/
module

public import ExoticS4.Lib.Lasagna.Compress
public import ExoticS4.Lib.Movie.CornerPasting
public import ExoticS4.Lib.Movie.CouponAssembly
public import ExoticS4.Lib.Movie.DiscPlacement
import ExoticS4.Lib.Movie.BallCharts

/-!
# Input-ball placement and coupon readings

Disjoint height windows give targets for the original input balls. The
ambient disc motion retains the whole filling, and its image determines the
coupon pieces and their common exterior.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric Function
open scoped Manifold ContDiff

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {height : X → ℝ}

/-- F l.587–598, 700–701. Shrink and move all input balls of an arbitrary
filling into distinct height windows within one connected reading region.
The motion transports the original charts, sphere links, dependent labels
and defining function together. Each target window need only meet the region. -/
theorem exists_motion_inputs_in_height_windows (F : Filling H X o c)
    {U : Set X} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hballs : ∀ i, (PastingBall.ofFilling F i).closedBall ⊆ U)
    (hh : Continuous height) (a b : Fin F.n → ℝ)
    (hw : ∀ i, (U ∩ height ⁻¹' Ioo (a i) (b i)).Nonempty)
    (hd : Pairwise (Disjoint on fun i => Ioo (a i) (b i))) :
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (K : Set X), IsCompact K ∧ K ⊆ U ∧
      (∀ t x, x ∉ K → Φ (t, x) = x) ∧
      ∀ i : Fin F.n, (PastingBall.ofFilling (move F Φ) i).closedBall ⊆
        height ⁻¹' Ioo (a i) (b i) := by
  obtain ⟨f, _, A, hfd, _, hfo, _, hA, hcover, _, _, hfU⟩ :=
    exists_disc_placements_avoiding_in F (Z := ∅) isClosed_empty
      (by simpa only [compl_empty] using (dense_univ : Dense (univ : Set X))) hU hballs
  choose x hx using hw
  choose g hg hgo using fun i =>
    exists_oriented_embedding_mem (o := o) (hU.inter (isOpen_Ioo.preimage hh)) (hx i)
  have hgd : Pairwise (Disjoint on fun i => range (g i)) :=
    fun i j hij => Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (hd hij) (hg i hi).2 (hg j hj).2
  obtain ⟨Φ, K, hK, hKU, hfix, hΦ⟩ :=
    TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint
      (by norm_num [← Module.finrank_eq_rank, finrank_euclideanSpace_fin] :
        1 < Module.rank ℝ E4) hU hconn f g hfd hgd hfU
      (fun i => (hg i).trans inter_subset_left) stdOrientation o hfo hgo hA
  refine ⟨Φ, K, hK, hKU, hfix, fun i => ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hcover i ⟨y, hy, rfl⟩
  exact (hg i ⟨z, (hΦ i hz).symm.trans (congrArg Φ.final hzy)⟩).2

/-- F l.587–598. Construct the separated coupon windows as well as the
ambient motion. A reading region whose height image contains an open interval
provides room for as many coupons as the filling contains. -/
theorem exists_motion_inputs_in_height_interval (F : Filling H X o c)
    {U : Set X} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hballs : ∀ i, (PastingBall.ofFilling F i).closedBall ⊆ U)
    (hh : Continuous height) {lo hi : ℝ} (hlt : lo < hi) (hspan : Ioo lo hi ⊆ height '' U) :
    ∃ (a b : Fin F.n → ℝ) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (K : Set X),
      (∀ i j, i < j → b i ≤ a j) ∧ (∀ i, lo < a i ∧ a i < b i ∧ b i < hi) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ t x, x ∉ K → Φ (t, x) = x) ∧
      ∀ i : Fin F.n, (PastingBall.ofFilling (move F Φ) i).closedBall ⊆
        height ⁻¹' Ioo (a i) (b i) := by
  let d : ℝ := (hi - lo) / (2 * (F.n : ℝ) + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr hlt) (by positivity)
  let a (i : Fin F.n) := lo + (2 * (i.val : ℝ) + 1) * d
  let b (i : Fin F.n) := lo + (2 * (i.val : ℝ) + 2) * d
  have horder (i j : Fin F.n) (hij : i < j) : b i ≤ a j :=
    have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have h' : 2 * (i.val : ℝ) + 2 ≤ 2 * (j.val : ℝ) + 1 := by linarith
    add_le_add_right (mul_le_mul_of_nonneg_right h' hd.le) lo
  have hd_mul : (2 * (F.n : ℝ) + 1) * d = hi - lo := by
    simpa only [d, mul_comm (2 * (F.n : ℝ) + 1)] using
      (div_mul_cancel₀ (hi - lo) (show (2 * (F.n : ℝ) + 1) ≠ 0 by positivity))
  have hends (i : Fin F.n) : lo < a i ∧ a i < b i ∧ b i < hi := by
    have hi' : (i.val : ℝ) + 1 ≤ (F.n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hab : 2 * (i.val : ℝ) + 1 < 2 * (i.val : ℝ) + 2 := by linarith
    have hb : 2 * (i.val : ℝ) + 2 < 2 * (F.n : ℝ) + 1 := by linarith
    exact ⟨lt_add_of_pos_right lo (mul_pos (by positivity) hd),
      add_lt_add_right (mul_lt_mul_of_pos_right hab hd) lo,
      calc
        b i < lo + (2 * (F.n : ℝ) + 1) * d :=
          add_lt_add_right (mul_lt_mul_of_pos_right hb hd) lo
        _ = hi := by rw [hd_mul, add_sub_cancel]⟩
  have hhit (i : Fin F.n) : (U ∩ height ⁻¹' Ioo (a i) (b i)).Nonempty :=
    let ⟨s, hs⟩ := exists_between (hends i).2.1
    let ⟨x, hx, hsx⟩ := hspan ⟨(hends i).1.trans hs.1, hs.2.trans (hends i).2.2⟩
    ⟨x, hx, show height x ∈ Ioo (a i) (b i) from hsx.symm ▸ hs⟩
  have hdisj : Pairwise (Disjoint on fun i => Ioo (a i) (b i)) := fun i j hij =>
    Set.disjoint_left.mpr fun _ hsi hsj =>
      (lt_or_gt_of_ne hij).elim
        (fun h => (hsj.1.trans (hsi.2.trans_le (horder i j h))).false)
        (fun h => (hsi.1.trans (hsj.2.trans_le (horder j i h))).false)
  obtain ⟨Φ, K, hK, hKU, hfix, hΦ⟩ :=
    exists_motion_inputs_in_height_windows F hU hconn hballs hh a b hhit hdisj
  exact ⟨a, b, Φ, K, horder, hends, hK, hKU, hfix, hΦ⟩

namespace CouponAssembly

/-- F l.583–598, 698–713. Read the physical coupons directly from the filling
once its closed balls lie strictly between their cuts. Each local continuation
is the actual sheet on the open height window. The complement of the closed
balls is the exterior, and each overlap retains the original full equation. -/
def ofFilling (F : Filling H X o c) (hh : Continuous height) (a b : Fin F.n → ℝ)
    (hball : ∀ i, (PastingBall.ofFilling F i).closedBall ⊆ height ⁻¹' Ioo (a i) (b i)) :
    CouponAssembly (PastingBall.ofFilling F) c height a b :=
  let K := ⋃ i, (PastingBall.ofFilling F i).closedBall
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (IsBallChart.continuousOn (F.isBallChart i))
  { exterior := CollaredSheet.ofFilling F Kᶜ hK.isClosed.isOpen_compl
    coupon := fun i =>
      { piece := CollaredSheet.ofFilling F (height ⁻¹' Ioo (a i) (b i)) (isOpen_Ioo.preimage hh)
        ball_in_piece := hball i
        ball_between_cuts := hball i
        radial := F.collar i }
    exterior_agrees := fun _ _ _ => ⟨Iff.rfl, rfl⟩
    pieces_agree := fun _ _ _ _ => ⟨Iff.rfl, rfl⟩
    covers := eq_univ_of_forall fun x =>
      (em (x ∈ K)).elim
        (fun hx => Or.inr (let ⟨i, hi⟩ := mem_iUnion.mp hx
          mem_iUnion.mpr ⟨i, hball i hi⟩))
        Or.inl
    disjoint := F.disjoint
    end_eq := ((show ∀ᶠ x in cocompact X, x ∈ Kᶜ from
      hK.compl_mem_cocompact).and F.end_eq).mono fun _ hx =>
      ⟨hx.1, hx.2.1, hx.2.2⟩ }

/-- F l.583–598, 698–713. Reading and reassembling these open continuations
recovers the entire original defining map and carrier. The chart and tag
identities follow from the coupon comparison with the identity enumeration. -/
theorem ofFilling_surface (F : Filling H X o c) (hh : Continuous height)
    (a b : Fin F.n → ℝ)
    (hball : ∀ i, (PastingBall.ofFilling F i).closedBall ⊆ height ⁻¹' Ioo (a i) (b i)) :
    ((ofFilling F hh a b hball).toFilling (Equiv.refl _)).surface = F.surface := by
  let A := ofFilling F hh a b hball
  have h : AgreeOn (A.toFilling (Equiv.refl _)).surface F.surface univ := fun x _ =>
    let hx : x ∈ A.exterior.domain ∪ (⋃ i, (A.coupon i).piece.domain) :=
      A.covers.symm ▸ mem_univ x
    hx.elim (A.toFilling_agrees_exterior (Equiv.refl _) x)
      (fun hp =>
        let ⟨i, hi⟩ := mem_iUnion.mp hp
        A.toFilling_agrees_coupon (Equiv.refl _) i x hi)
  exact congrArg₂ SurfaceData.mk (Set.ext fun x => (h x (mem_univ x)).1)
    (funext fun x => (h x (mem_univ x)).2)

end CouponAssembly

universe v

/-- F l.589–598. Moving coupons inside the active region preserves all
protected contacts and their full product equations if the motion fixes the
closed protected locus and the complete patch tubes. The reading uses the
same projected profiles throughout this placement. -/
theorem BallReadingContext.hasProductCollars_move_of_fixed
    {S : Syntax.{0, v} (Filling H X o c)} (B : BallReadingContext S)
    {F : Filling H X o c} (hF : B.HasProductCollars F)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) {U : Set X}
    (hfix : ∀ x ∉ U, Φ.final x = x)
    (hC : Disjoint (closure (B.collars : Set X)) U)
    (hP : ∀ P ∈ B.productPatches, Disjoint (B.chart.val '' (P.tube : Set E4)) U) :
    B.HasProductCollars (move F Φ) :=
  have hagree : AgreeOn (move F Φ).surface F.surface Uᶜ := fun x hx =>
    have hinv : Φ.final.symm x = x :=
      Φ.final.injective ((Φ.final.apply_symm_apply x).trans (hfix x hx).symm)
    ⟨(F.surface.mem_map_carrier Φ.final.toEquiv x).trans
        (congrArg (· ∈ F.surface.carrier) hinv).to_iff,
      congrArg F.surface.f hinv⟩
  ⟨fun z hz hc hs =>
    hF.1 z hz hc ((hagree _ (Set.disjoint_left.mp hC hc)).1.mp hs),
    fun P hp z hz =>
      let h := hagree _ (Set.disjoint_left.mp (hP P hp) (mem_image_of_mem B.chart.val hz))
      let hprod := hF.2 P hp z hz
      ⟨h.1.trans hprod.1, h.2.trans hprod.2⟩⟩

/-- F l.589–598, 698–713. The same Design B context reads the reassembled
coupons with the original protected profiles. Since both the physical
contacts and the spatial equations are unchanged, the context's joint
projected crossing and no-triple conditions apply with the same witnesses. -/
theorem CouponAssembly.ofFilling_hasProductCollars
    {S : Syntax.{0, v} (Filling H X o c)} (B : BallReadingContext S)
    {F : Filling H X o c} (hF : B.HasProductCollars F)
    (hh : Continuous height) (a b : Fin F.n → ℝ)
    (hball : ∀ i, (PastingBall.ofFilling F i).closedBall ⊆ height ⁻¹' Ioo (a i) (b i)) :
    B.HasProductCollars ((ofFilling F hh a b hball).toFilling (Equiv.refl _)) := by
  simpa only [BallReadingContext.HasProductCollars, ofFilling_surface] using hF

end ExoticS4.Movie
