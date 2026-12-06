module

public import ExoticS4.Lib.Movie.ReadingFlagSource
public import ExoticS4.Lib.Movie.BallProductRecut

/-!
# Initial ordinary admission for a graphical core

F l.587–598. An actual reading core that is a smooth graph over a planar
coordinate and movie height has an ordinary endpoint in that chart.
The shared product profiles and the exterior compatibility are retained.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Set
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {s : ℝ}

/-- F l.587–601. An injective immersed projection with regular height
has no ordinary event in the core. All ordinary-slice tests then hold. -/
theorem RegularFlagSlice.of_injective_projection
    (injective : InjOn (A.projection s) A.core)
    (immersed : ∀ p ∈ A.core, ¬ A.IsBranch s p)
    (height : ∀ p ∈ A.core, ¬ A.IsHeightCritical s p) :
    RegularFlagSlice A s :=
  let noMultiple {n : ℕ} (q : A.multiple n) (hs : q.val.1 = s)
      (hq : ∀ i, q.val.2 i ∈ A.core) {i j : Fin n} (hne : i ≠ j) : False :=
    hne (q.property.1 (injective (hq i) (hq j) (hs ▸ q.property.2 i j)))
  { single := fun p hp h => (h.elim (immersed p hp) (height p hp)).elim
    isolated_height_critical := fun p hp h => (height p hp h).elim
    double := fun q hs hq => (noMultiple q hs hq (i := 0) (j := 1) (by decide)).elim
    triple := fun q hs hq => (noMultiple q hs hq (i := 0) (j := 1) (by decide)).elim
    regular_multiple_at_time := fun k hk _ q hs hq =>
      (noMultiple q hs hq (i := ⟨0, Nat.succ_pos k⟩) (j := ⟨1, Nat.lt_succ_of_le hk⟩)
        (fun h => Nat.zero_ne_one (congrArg Fin.val h))).elim
    no_quadruple := fun q hs hq => noMultiple q hs hq (i := 0) (j := 1) (by decide)
    distinct_heights := fun c _ hc _ h _ _ => False.elim <| h.elim
      (fun ⟨p, hp, hevent⟩ =>
        let hcore : p ∈ A.core := c.in_core (hp.symm ▸ Set.mem_singleton p)
        hevent.elim (fun ht => height p hcore (hc ▸ ht.1))
          (fun hb => immersed p hcore (hc ▸ hb.1)))
      (fun h => h.elim
        (fun ⟨q, hq, hl, _⟩ => noMultiple q (hq.trans hc)
          (fun i => c.in_core (hl.1.symm ▸ Set.mem_range_self i)) (i := 0) (j := 1) (by decide))
        (fun ⟨q, hq, hl, _⟩ => noMultiple q (hq.trans hc)
          (fun i => c.in_core (hl.1.symm ▸ Set.mem_range_self i)) (i := 0) (j := 1) (by decide))) }

/-- A smooth reading sheet that keeps the first planar coordinate and the
actual height as its global source coordinates (F l.587–598). -/
def readingGraph (planar depth : FlagSourcePlane → ℝ) (p : FlagSourcePlane) :
    FlagAmbientSpace :=
  ((p.1, planar p, p.2), depth p)

private theorem mfderiv_injective_of_leftInverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : FlagSourcePlane → E} {g : E → FlagSourcePlane}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hg_f : LeftInverse g f)
    (p : FlagSourcePlane) :
    Injective (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, E) f p) :=
  have chain := mfderiv_comp p (hg.contMDiff.mdifferentiableAt (by simp))
    (hf.contMDiff.mdifferentiableAt (by simp))
  have left : LeftInverse (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, FlagSourcePlane) g (f p))
      (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, E) f p) :=
    have identity : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, FlagSourcePlane) g (f p)).comp
        (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, E) f p) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, FlagSourcePlane) p) := by
      rw [← chain, hg_f.comp_eq_id, mfderiv_id]
    fun v => DFunLike.congr_fun identity v
  left.injective

/-- The reading graph is a genuine stationary flag family. The exact
compact source core can have any shape, including input holes
(F l.587–598). -/
def graphicalFlag (K : Set FlagSourcePlane) (hK : IsCompact K)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth) : FlagFamily FlagSourcePlane :=
  let select : FlagAmbientSpace → FlagSourcePlane := fun p => (p.1.1, p.1.2.2)
  let hs : ContDiff ℝ ∞ select :=
    (contDiff_fst.fst).prodMk (contDiff_fst.snd.snd)
  let hg : ContDiff ℝ ∞ (readingGraph planar depth) :=
    (contDiff_fst.prodMk (hp.prodMk contDiff_snd)).prodMk hd
  let hleft : LeftInverse select (readingGraph planar depth) := fun _ => rfl
  { embed := fun _ => readingGraph planar depth
    smooth := hg.contMDiff.comp contMDiff_snd
    embedding := fun _ => hleft.isEmbedding hs.continuous hg.continuous
    immersion := by
      exact fun _ => mfderiv_injective_of_leftInverse hg hs hleft
    core := K
    compact_core := hK }

/-- All times of a stationary graphical reading satisfy ordinary
projection and height tests (F l.587–598). -/
theorem graphicalFlag_regular {K : Set FlagSourcePlane} (hK : IsCompact K)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth) (s : ℝ) :
    RegularFlagSlice (graphicalFlag K hK hp hd) s :=
  let select : FlagProjectionSpace → FlagSourcePlane := fun p => (p.1, p.2.2)
  let hleft : LeftInverse select ((graphicalFlag K hK hp hd).projection s) := fun _ => rfl
  .of_injective_projection hleft.injective.injOn
    (fun p _ h => h (mfderiv_injective_of_leftInverse
      (contDiff_fst.prodMk (hp.prodMk contDiff_snd))
      (contDiff_fst.prodMk contDiff_snd.snd) hleft p))
    (fun p _ h =>
      let hz : mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) Prod.snd p = 0 := h
      let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) p
      let e' := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2
      (one_ne_zero : (1 : ℝ) ≠ 0) (e'.symm.injective (by
        simpa only [e, e', mfderiv_eq_fderiv, fderiv_snd, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
          show (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = (1 : ℝ) from rfl,
          zero_apply, map_zero] using
          DFunLike.congr_fun hz (e.symm (0, 1)))))

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax (Filling H X o c)}

namespace BallReadingContext

/-- The normalized graphical core gives a first admitted endpoint with the
actual original filling as its ordinary representative (F l.587–598). -/
theorem admissible_of_readingGraph (b : BallReadingContext S) {F : Filling H X o c}
    (compatible : b.compatible F) (products : b.HasProductCollars F)
    {K : Set FlagSourcePlane} (hK : IsCompact K)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (core : readingGraph planar depth '' K =
      ballFlagCoordinates '' (readingSurface b.chart.val F).carrier) :
    b.admissible F :=
  let g : OrdinaryBallSlice b.chart.val F :=
    { Source := FlagSourcePlane
      family := graphicalFlag K hK hp hd
      time := 0
      time_mem := ⟨le_rfl, zero_le_one⟩
      carrier := core
      regular := graphicalFlag_regular hK hp hd 0
      nonexceptional := fun q heq => (ne_of_gt q.active.1) heq }
  ⟨compatible, products, F,
    RelativeBallIsotopic.of_sameGerm (Equiv.refl _) (fun _ => rfl) (fun _ => .rfl)
      (SurfaceData.SameGerm.refl _),
    products, ⟨g⟩⟩

/-- Transfer the first graphical admission along an actual relative motion
that fixes an open neighbourhood of the closed protected collar. The
second endpoint may have a different core (F l.587–598). -/
theorem exists_common_admission_of_readingGraph (b : BallReadingContext S)
    {F G : Filling H X o c} {W : Set X} (hW : IsOpen W)
    (room : closure (b.collars : Set X) ⊆ W)
    (motion : RelativeBallIsotopic b.chart.val W F G)
    (compatible_F : b.compatible F) (compatible_G : b.compatible G)
    (products : b.HasProductCollars F) {K : Set FlagSourcePlane} (hK : IsCompact K)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (core : readingGraph planar depth '' K =
      ballFlagCoordinates '' (readingSurface b.chart.val F).carrier) :
    ∃ patches : Set BallProductPatch,
      ∃ href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube,
      let B := b.refinePatches patches href
      B.admissible F ∧ B.admissible G ∧
        RelativeBallIsotopic B.chart.val B.collars F G :=
  b.exists_common_admission_refining_patches hW room motion
    (b.admissible_of_readingGraph compatible_F products hK hp hd core) compatible_G

end BallReadingContext
end ExoticS4.Movie
