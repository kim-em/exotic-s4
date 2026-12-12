import ExoticS4.Lib.Gl2.BrundanStroppel.CornerEmbedding
import ExoticS4.Lib.Homological.Hochschild.DeletionBound
import ExoticS4.Paper.PlanarHom.MatchingFoamCutModel

/-!
# All-arity Brundan–Stroppel bound via maximal-idempotent deletion

This file proves `GComplex.BrundanStroppelBound` (node `III.2f`) for every arity `m : ℕ` and
every reference matching `r : Matching m` given a field `k` and `hT : Transcendental k P.teeVal`
(paper X, lines 3984–4012; Brundan–Stroppel I, (6.7)–(6.8), Theorem 4.4, Corollary 4.5):

1. For every prefix-order lower set `L : Set (Weight m)`, the surviving basis diagrams with middle
   weight in `L` form a quotient dg category `extendedBlockQuotient hT r L hL` of
   `extendedBlockDGCat hT r` (quotienting by the two-sided upper-set ideal `middleWeightSub k Lᶜ`).
2. Deleting a maximum-rank weight `μ ∈ L` yields a quotient dg functor
   `extendedBlockQuotient hT r L → extendedBlockQuotient hT r (L.erase μ)` satisfying every
   hypothesis of `Hochschild.DeletionStep.ofIdeal`.
3. Strong induction on `L.card` proves `Hochschild.HasDeletionSequence (extendedBlockDGCat hT r)`.
4. Combining this with the faithful dg functor `matchingDiskToExtendedBlock` from
   `CornerEmbedding.lean` and
   `Gl2.Annular.normalizedComplex_brundanStroppelBound_of_deletionSequence` yields
   `normalizedComplex_brundanStroppelBound` for all arities `m` with no extra hypotheses.
-/

noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel

open TensorProduct Hochschild

/-! ### Lower-set quotient dg categories of the extended block -/

section LowerSetQuotient

variable {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching (2 * m))

/-- A set of weights is a lower set in prefix order if it is downward-closed under `PrefixLE`. -/
def IsPrefixLowerSet (L : Set (Weight m)) : Prop :=
  ∀ u v : Weight m, v ∈ L → u.PrefixLE v → u ∈ L

theorem IsPrefixLowerSet.compl_upper {L : Set (Weight m)} (hL : IsPrefixLowerSet L) :
    ∀ u v : Weight m, u ∈ Lᶜ → u.PrefixLE v → v ∈ Lᶜ :=
  fun u v hu huv hv => hu (hL u v hv huv)

/-- Inclusion of surviving basis diagrams into `ExtendedHom k a b`. -/
def survivingLift (k : Type) [Field k] (L : Set (Weight m)) (a b : Weight m) :
    (SurvivingDiagram L a b →₀ k) →ₗ[k] ExtendedHom k a b :=
  Finsupp.lmapDomain k k Subtype.val

@[simp] theorem survivingProj_survivingLift (L : Set (Weight m)) (a b : Weight m)
    (x : SurvivingDiagram L a b →₀ k) :
    survivingProj k L a b (survivingLift k L a b x) = x :=
  Finsupp.leftInverse_lcomapDomain_mapDomain Subtype.val Subtype.val_injective x

theorem survivingProj_eq_zero_iff (L : Set (Weight m)) {a b : Weight m} (f : ExtendedHom k a b) :
    survivingProj k L a b f = 0 ↔ f ∈ middleWeightSub k Lᶜ a b := by
  constructor
  · intro hf d hd hmem
    have h0 : survivingProj k L a b f ⟨d, hmem⟩ = 0 := by rw [hf]; rfl
    exact hd h0
  · intro hf
    ext d
    by_contra hne
    exact hf d.val hne d.property

private theorem sub_survivingLift_survivingProj_mem (L : Set (Weight m)) {a b : Weight m}
    (f : ExtendedHom k a b) :
    f - survivingLift k L a b (survivingProj k L a b f) ∈ middleWeightSub k Lᶜ a b := by
  rw [← survivingProj_eq_zero_iff, map_sub, survivingProj_survivingLift, sub_self]

/-- The bilinear product on surviving Hom spaces, obtained by lifting, multiplying in
`projectedClosureComp`, and projecting back to `L`. -/
def survivingComp (L : Set (Weight m)) (a b c : Weight m) :
    (SurvivingDiagram L a b →₀ k) →ₗ[k] (SurvivingDiagram L b c →₀ k) →ₗ[k]
      (SurvivingDiagram L a c →₀ k) :=
  (LinearMap.llcomp k _ _ _ (survivingProj k L a c) ∘ₗ
    (projectedClosureCompBilin hT r a b c ∘ₗ survivingLift k L a b)).compl₂ (survivingLift k L b c)

@[simp] theorem survivingComp_apply (L : Set (Weight m)) {a b c : Weight m}
    (x : SurvivingDiagram L a b →₀ k) (y : SurvivingDiagram L b c →₀ k) :
    survivingComp hT r L a b c x y =
      survivingProj k L a c
        (projectedClosureComp hT r (survivingLift k L a b x) (survivingLift k L b c y)) := rfl

/-- Projecting onto a prefix lower set is multiplicative with respect to `projectedClosureComp`. -/
theorem survivingProj_projectedClosureComp {L : Set (Weight m)} (hL : IsPrefixLowerSet L)
    {a b c : Weight m} (f : ExtendedHom k a b) (g : ExtendedHom k b c) :
    survivingProj k L a c (projectedClosureComp hT r f g) =
      survivingComp hT r L a b c (survivingProj k L a b f) (survivingProj k L b c g) := by
  have h1 := (survivingProj_eq_zero_iff (k := k) L _).2 <|
    projectedClosureComp_mem_upperIdeal_left hT r hL.compl_upper
      (sub_survivingLift_survivingProj_mem (k := k) L f) g
  have h2 := (survivingProj_eq_zero_iff (k := k) L _).2 <|
    projectedClosureComp_mem_upperIdeal_right hT r hL.compl_upper
      (survivingLift k L a b (survivingProj k L a b f))
      (sub_survivingLift_survivingProj_mem (k := k) L g)
  have h1' : survivingProj k L a c (projectedClosureComp hT r f g) =
      survivingProj k L a c
        (projectedClosureComp hT r (survivingLift k L a b (survivingProj k L a b f)) g) := by
    have hsub : projectedClosureComp hT r (f - survivingLift k L a b (survivingProj k L a b f)) g =
        projectedClosureComp hT r f g -
          projectedClosureComp hT r (survivingLift k L a b (survivingProj k L a b f)) g :=
      LinearMap.congr_fun (map_sub (projectedClosureCompBilin hT r a b c) _ _) g
    rw [hsub, map_sub, sub_eq_zero] at h1
    exact h1
  have h2' : survivingProj k L a c
        (projectedClosureComp hT r (survivingLift k L a b (survivingProj k L a b f)) g) =
      survivingComp hT r L a b c (survivingProj k L a b f) (survivingProj k L b c g) := by
    have hsub : projectedClosureComp hT r (survivingLift k L a b (survivingProj k L a b f))
          (g - survivingLift k L b c (survivingProj k L b c g)) =
        projectedClosureComp hT r (survivingLift k L a b (survivingProj k L a b f)) g -
          projectedClosureComp hT r (survivingLift k L a b (survivingProj k L a b f))
            (survivingLift k L b c (survivingProj k L b c g)) :=
      map_sub (projectedClosureCompBilin hT r a b c _) _ _
    rw [hsub, map_sub, sub_eq_zero] at h2
    exact h2
  exact h1'.trans h2'

/-- The surviving identity morphism at weight `a` in the quotient by `Lᶜ`. -/
def survivingId (k : Type) [Field k] (L : Set (Weight m)) (a : Weight m) :
    SurvivingDiagram L a a →₀ k :=
  survivingProj k L a a (Finsupp.single (identityDiagram a) 1)

theorem survivingComp_assoc {L : Set (Weight m)} (hL : IsPrefixLowerSet L) {a b c e : Weight m}
    (x : SurvivingDiagram L a b →₀ k) (y : SurvivingDiagram L b c →₀ k)
    (z : SurvivingDiagram L c e →₀ k) :
    survivingComp hT r L a c e (survivingComp hT r L a b c x y) z =
      survivingComp hT r L a b e x (survivingComp hT r L b c e y z) := by
  have h1 : survivingComp hT r L a c e (survivingComp hT r L a b c x y) z =
      survivingProj k L a e (projectedClosureComp hT r
        (projectedClosureComp hT r (survivingLift k L a b x) (survivingLift k L b c y))
        (survivingLift k L c e z)) := by
    rw [survivingProj_projectedClosureComp hT r hL, survivingProj_survivingLift]
    rfl
  have h2 : survivingComp hT r L a b e x (survivingComp hT r L b c e y z) =
      survivingProj k L a e (projectedClosureComp hT r (survivingLift k L a b x)
        (projectedClosureComp hT r (survivingLift k L b c y) (survivingLift k L c e z))) := by
    rw [survivingProj_projectedClosureComp hT r hL, survivingProj_survivingLift]
    rfl
  rw [h1, h2, projectedClosureComp_assoc]

theorem survivingComp_id_left {L : Set (Weight m)} (hL : IsPrefixLowerSet L) {a b : Weight m}
    (y : SurvivingDiagram L a b →₀ k) :
    survivingComp hT r L a a b (survivingId k L a) y = y := by
  have h : survivingComp hT r L a a b (survivingProj k L a a (Finsupp.single (identityDiagram a) 1))
      (survivingProj k L a b (survivingLift k L a b y)) =
      survivingProj k L a b
        (projectedClosureComp hT r (Finsupp.single (identityDiagram a) 1)
          (survivingLift k L a b y)) :=
    (survivingProj_projectedClosureComp hT r hL _ _).symm
  rw [survivingProj_survivingLift, projectedClosureComp_id_left,
    survivingProj_survivingLift] at h
  exact h

theorem survivingComp_id_right {L : Set (Weight m)} (hL : IsPrefixLowerSet L) {a b : Weight m}
    (x : SurvivingDiagram L a b →₀ k) :
    survivingComp hT r L a b b x (survivingId k L b) = x := by
  have h : survivingComp hT r L a b b (survivingProj k L a b (survivingLift k L a b x))
      (survivingProj k L b b (Finsupp.single (identityDiagram b) 1)) =
      survivingProj k L a b
        (projectedClosureComp hT r (survivingLift k L a b x)
          (Finsupp.single (identityDiagram b) 1)) :=
    (survivingProj_projectedClosureComp hT r hL _ _).symm
  rw [survivingProj_survivingLift, projectedClosureComp_id_right,
    survivingProj_survivingLift] at h
  exact h

/-- The degree-`q` homogeneous piece of `SurvivingDiagram L a b →₀ k`. -/
def survivingHomDeg (k : Type) [Field k] (L : Set (Weight m)) (a b : Weight m) (q : ℤ) :
    Submodule k (SurvivingDiagram L a b →₀ k) :=
  Submodule.span k (Set.range fun d : {d : SurvivingDiagram L a b // (d.val.degree : ℤ) = q} =>
    Finsupp.single d.val (1 : k))

/-- `SurvivingDiagram L a b →₀ k` as a bigraded complex concentrated in homological degree `0`. -/
def survivingHomComplex (k : Type) [Field k] (L : Set (Weight m)) (a b : Weight m) :
    GComplex k where
  V := SurvivingDiagram L a b →₀ k
  deg h q := if h = 0 then survivingHomDeg k L a b q else ⊥
  d := 0
  sgn := LinearMap.id
  isInternal := by
    classical
    have hli : LinearIndependent k
        (fun d : SurvivingDiagram L a b => Finsupp.single d (1 : k)) :=
      Finsupp.basisSingleOne.linearIndependent
    have hspan : Submodule.span k
        (Set.range fun d : SurvivingDiagram L a b => Finsupp.single d (1 : k)) = ⊤ :=
      Finsupp.basisSingleOne.span_eq
    have himg (q : ℤ) : survivingHomDeg k L a b q =
        Submodule.span k ((fun d : SurvivingDiagram L a b => Finsupp.single d (1 : k)) ''
          {d | (d.val.degree : ℤ) = q}) := by
      unfold survivingHomDeg; congr 1; ext f; simp
    have hint : DirectSum.IsInternal (survivingHomDeg k L a b) := by
      refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun q => ?_) ?_
      · have hdisj : Disjoint {d : SurvivingDiagram L a b | (d.val.degree : ℤ) = q}
            {d : SurvivingDiagram L a b | (d.val.degree : ℤ) ≠ q} :=
          Set.disjoint_left.2 fun _ h1 h2 => h2 h1
        rw [himg]
        refine (hli.disjoint_span_image hdisj).mono_right (iSup₂_le fun j hj => ?_)
        rw [himg]
        exact Submodule.span_mono (Set.image_mono fun d hd => by
          rw [Set.mem_ofPred_eq] at hd ⊢; rw [hd]; exact hj)
      · rw [eq_top_iff, ← hspan, Submodule.span_le]
        rintro _ ⟨d, rfl⟩
        exact Submodule.mem_iSup_of_mem (d.val.degree : ℤ) (Submodule.subset_span ⟨⟨d, rfl⟩, rfl⟩)
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun p => ?_) ?_
    · by_cases hp : p.1 = 0
      · rw [ite_eq_left hp]
        refine (hint.submodule_iSupIndep p.2).mono_right (iSup₂_le fun p' hp' => ?_)
        by_cases hp'0 : p'.1 = 0
        · rw [ite_eq_left hp'0]
          exact le_iSup₂_of_le p'.2 (fun h => hp' (Prod.ext (hp'0.trans hp.symm) h)) le_rfl
        · rw [ite_eq_right hp'0]; exact bot_le
      · rw [ite_eq_right hp]; exact disjoint_bot_left
    · rw [eq_top_iff, ← hint.submodule_iSup_eq_top]
      exact iSup_le fun q => le_iSup_of_le (0, q) (by simp)
  d_sq := by simp
  d_deg := fun _ _ _ _ => by simp
  sgn_deg := fun h _ _ hx => by
    by_cases hh : h = 0
    · subst hh; simp
    · rw [ite_eq_right hh] at hx; rw [(Submodule.mem_bot k).1 hx]; simp

private theorem survivingLift_mem_extendedHomDeg (L : Set (Weight m)) {a b : Weight m} {q : ℤ}
    {x : SurvivingDiagram L a b →₀ k} (hx : x ∈ survivingHomDeg k L a b q) :
    survivingLift k L a b x ∈ extendedHomDeg k a b q := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨d, hd⟩, rfl⟩ := h
    dsimp only
    change Finsupp.mapDomain Subtype.val (Finsupp.single d (1 : k)) ∈ extendedHomDeg k a b q
    rw [Finsupp.mapDomain_single]
    exact Submodule.subset_span ⟨⟨d.val, hd⟩, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

private theorem survivingProj_single_of_mem (L : Set (Weight m)) {a b : Weight m}
    (d : ExtendedHomDiagram a b) (hd : d.val ∈ L) :
    survivingProj k L a b (Finsupp.single d (1 : k)) = Finsupp.single ⟨d, hd⟩ (1 : k) := by
  classical
  ext e
  change Finsupp.single d (1 : k) e.val = Finsupp.single ⟨d, hd⟩ (1 : k) e
  simp only [Finsupp.single_apply, Subtype.ext_iff]

private theorem survivingProj_single_of_notMem (L : Set (Weight m)) {a b : Weight m}
    (d : ExtendedHomDiagram a b) (hd : d.val ∉ L) :
    survivingProj k L a b (Finsupp.single d (1 : k)) = 0 := by
  classical
  ext e
  change Finsupp.single d (1 : k) e.val = 0
  rw [Finsupp.single_apply, ite_eq_right]
  intro h
  exact hd (h ▸ e.property)

private theorem survivingProj_mem_survivingHomDeg (L : Set (Weight m)) {a b : Weight m} {q : ℤ}
    {x : ExtendedHom k a b} (hx : x ∈ extendedHomDeg k a b q) :
    survivingProj k L a b x ∈ survivingHomDeg k L a b q := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨d, hd⟩, rfl⟩ := h
    dsimp only
    by_cases hmem : d.val ∈ L
    · rw [survivingProj_single_of_mem L d hmem]
      exact Submodule.subset_span ⟨⟨⟨d, hmem⟩, hd⟩, rfl⟩
    · rw [survivingProj_single_of_notMem L d hmem]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

/-- **Quotient dg category of the extended block `K^m_m`** by the two-sided upper-set ideal
`middleWeightSub k Lᶜ` for a prefix lower set `L : Set (Weight m)`. -/
def extendedBlockQuotient (L : Set (Weight m)) (hL : IsPrefixLowerSet L) : DGCat k where
  Obj := Weight m
  Hom a b := survivingHomComplex k L a b
  comp a b c :=
    { f := TensorProduct.lift (survivingComp hT r L a b c).flip
      comm := by
        have hd : ((survivingHomComplex k L b c).tensor (survivingHomComplex k L a b)).d = 0 := by
          change TensorProduct.map (0 : _ →ₗ[k] _) LinearMap.id +
            TensorProduct.map LinearMap.id (0 : _ →ₗ[k] _) = 0
          rw [TensorProduct.map_zero_left, TensorProduct.map_zero_right]
          exact add_zero _
        refine LinearMap.ext fun t => (congrArg _ (LinearMap.congr_fun hd t)).trans (map_zero _)
      deg_le := fun h q => GComplex.tensorDeg_le _ _ fun a' b' x y hx hy => by
        have key : TensorProduct.lift (survivingComp hT r L a b c).flip (x ⊗ₜ[k] y) =
            survivingComp hT r L a b c y x := TensorProduct.lift.tmul x y
        change TensorProduct.lift (survivingComp hT r L a b c).flip (x ⊗ₜ[k] y) ∈
          (if h = 0 then survivingHomDeg k L a c q else ⊥)
        rw [key]
        change x ∈ (if a' = 0 then survivingHomDeg k L b c b' else ⊥) at hx
        change y ∈ (if h - a' = 0 then survivingHomDeg k L a b (q - b') else ⊥) at hy
        by_cases ha : a' = 0
        · by_cases hh : h - a' = 0
          · rw [ite_eq_left ha] at hx
            rw [ite_eq_left hh] at hy
            rw [ite_eq_left (by omega : h = 0)]
            have hx' : survivingLift k L b c x ∈ ((extendedBlockDGCat hT r).Hom b c).deg 0 b' := by
              change survivingLift k L b c x ∈ (if (0 : ℤ) = 0 then extendedHomDeg k b c b' else ⊥)
              rw [ite_eq_left rfl]
              exact survivingLift_mem_extendedHomDeg (k := k) L hx
            have hy' : survivingLift k L a b y ∈
                ((extendedBlockDGCat hT r).Hom a b).deg 0 (q - b') := by
              change survivingLift k L a b y ∈
                (if (0 : ℤ) = 0 then extendedHomDeg k a b (q - b') else ⊥)
              rw [ite_eq_left rfl]
              exact survivingLift_mem_extendedHomDeg (k := k) L hy
            have hcomp := (extendedBlockDGCat hT r).compL_mem a b c hx' hy'
              (h := 0) (q := q) (by omega) (by omega)
            have hcomp' : projectedClosureComp hT r (survivingLift k L a b y)
                (survivingLift k L b c x) ∈ extendedHomDeg k a c q := hcomp
            exact survivingProj_mem_survivingHomDeg L hcomp'
          · rw [ite_eq_right hh] at hy
            have hy0 : (y : SurvivingDiagram L a b →₀ k) = 0 := (Submodule.mem_bot k).1 hy
            have h0 : survivingComp hT r L a b c y x = 0 :=
              (congrArg (fun z => survivingComp hT r L a b c z x) hy0).trans
                (LinearMap.congr_fun (map_zero (survivingComp hT r L a b c)) x)
            rw [h0]
            exact zero_mem _
        · rw [ite_eq_right ha] at hx
          have hx0 : (x : SurvivingDiagram L b c →₀ k) = 0 := (Submodule.mem_bot k).1 hx
          have h0 : survivingComp hT r L a b c y x = 0 :=
            (congrArg (survivingComp hT r L a b c y) hx0).trans (map_zero _)
          rw [h0]
          exact zero_mem _ }
  id a := survivingId k L a
  id_deg a := by
    change survivingProj k L a a (Finsupp.single (identityDiagram a) 1) ∈
      (if (0 : ℤ) = 0 then survivingHomDeg k L a a 0 else ⊥)
    rw [ite_eq_left rfl]
    exact survivingProj_mem_survivingHomDeg L (Submodule.subset_span ⟨⟨identityDiagram a, by simp⟩,
      rfl⟩)
  id_closed _ := rfl
  id_comp _ _ f := survivingComp_id_right hT r hL f
  comp_id _ _ f := survivingComp_id_left hT r hL f
  assoc _ _ _ _ f g h := (survivingComp_assoc hT r hL f g h).symm

/-- Projection from surviving diagrams in `L` to surviving diagrams in a smaller lower set `L' ⊆ L`.
-/
def survivingDrop (k : Type) [Field k] {L L' : Set (Weight m)} (a b : Weight m) :
    (SurvivingDiagram L a b →₀ k) →ₗ[k] (SurvivingDiagram L' a b →₀ k) :=
  survivingProj k L' a b ∘ₗ survivingLift k L a b

private theorem survivingDrop_survivingProj {L L' : Set (Weight m)} (hsub : L' ⊆ L)
    {a b : Weight m} (f : ExtendedHom k a b) :
    survivingDrop k (L := L) (L' := L') a b (survivingProj k L a b f) =
      survivingProj k L' a b f := by
  have hmem : f - survivingLift k L a b (survivingProj k L a b f) ∈ middleWeightSub k L'ᶜ a b :=
    fun d hd => fun hL' => sub_survivingLift_survivingProj_mem (k := k) L f d hd (hsub hL')
  have h0 := (survivingProj_eq_zero_iff (k := k) L' _).2 hmem
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- The quotient dg functor `extendedBlockQuotient L → extendedBlockQuotient L'` for nested
prefix lower sets `L' ⊆ L`. -/
def extendedBlockQuotFunctor {L L' : Set (Weight m)} (hL : IsPrefixLowerSet L)
    (hL' : IsPrefixLowerSet L') (hsub : L' ⊆ L) :
    DGCat.DGFunctor (extendedBlockQuotient hT r L hL) (extendedBlockQuotient hT r L' hL') where
  obj := id
  map := fun (a b : Weight m) =>
    { f := survivingDrop k (L := L) (L' := L') a b
      comm := LinearMap.ext fun _ => by
        change survivingDrop k (L := L) (L' := L') a b 0 = 0
        exact map_zero _
      deg_le h q := by
        by_cases hh : h = 0
        · subst hh
          intro x hx
          exact survivingProj_mem_survivingHomDeg L' (survivingLift_mem_extendedHomDeg L hx)
        · intro x hx
          change x ∈ (if h = 0 then survivingHomDeg k L a b q else ⊥) at hx
          rw [ite_eq_right hh] at hx
          have hx0 : (x : SurvivingDiagram L a b →₀ k) = 0 := (Submodule.mem_bot k).1 hx
          have h0 : survivingDrop k (L := L) (L' := L') a b x = 0 :=
            (congrArg (survivingDrop k (L := L) (L' := L') a b) hx0).trans (map_zero _)
          change survivingDrop k (L := L) (L' := L') a b x ∈
            ((extendedBlockQuotient hT r L' hL').Hom a b).deg h q
          rw [h0]
          exact zero_mem _ }
  map_id := fun (a : Weight m) =>
    survivingDrop_survivingProj hsub (Finsupp.single (identityDiagram a) 1)
  map_comp := fun (a b c : Weight m) (f : SurvivingDiagram L a b →₀ k)
      (g : SurvivingDiagram L b c →₀ k) => by
    change survivingDrop k (L := L) (L' := L') a c
        (survivingProj k L a c
          (projectedClosureComp hT r (survivingLift k L a b f) (survivingLift k L b c g))) =
      survivingComp hT r L' a b c
        (survivingDrop k (L := L) (L' := L') a b f)
        (survivingDrop k (L := L) (L' := L') b c g)
    rw [survivingDrop_survivingProj hsub, survivingProj_projectedClosureComp hT r hL']
    rfl

end LowerSetQuotient

/-! ### Maximal-label deletion step and strong induction on `L.card` -/

section DeletionSequence

variable {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching (2 * m))

/-- Removing a maximum-rank weight from a finite prefix lower set preserves the lower-set
property. -/
theorem isPrefixLowerSet_erase_max {L : Finset (Weight m)}
    (hL : IsPrefixLowerSet (L : Set (Weight m))) {μ : Weight m}
    (hmax : ∀ v ∈ L, Weight.rank v ≤ Weight.rank μ) :
    IsPrefixLowerSet ((L.erase μ : Finset (Weight m)) : Set (Weight m)) := by
  intro u v hv huv
  rw [Finset.mem_coe, Finset.mem_erase] at hv ⊢
  refine ⟨?_, hL u v hv.2 huv⟩
  intro hu
  subst hu
  exact (not_lt_of_ge (hmax v hv.2)) (Weight.rank_lt_of_prefixLE_ne huv hv.1.symm)

private theorem quotient_comp_eq_maximumMulMap (L : Set (Weight m)) (hL : IsPrefixLowerSet L)
    (a μ c : Weight m) :
    ((extendedBlockQuotient hT r L hL).comp a μ c).f =
      (maximumMulMap hT r L a c μ).comp (TensorProduct.comm k _ _).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

/-- One maximal-idempotent deletion step removing a maximum-rank weight `μ ∈ L` from
`extendedBlockQuotient hT r L hL` (Brundan–Stroppel I, Corollary 4.5; paper X, lines 3997–4007). -/
def extendedBlockDeletionStep {L : Finset (Weight m)}
    (hL : IsPrefixLowerSet (L : Set (Weight m))) {μ : Weight m} (hμ : μ ∈ L)
    (hmax : ∀ v ∈ L, Weight.rank v ≤ Weight.rank μ) :
    Hochschild.DeletionStep
      (extendedBlockQuotient hT r (L : Set (Weight m)) hL)
      (extendedBlockQuotient hT r ((L.erase μ : Finset (Weight m)) : Set (Weight m))
        (isPrefixLowerSet_erase_max hL hmax)) := by
  classical
  let hL' := isPrefixLowerSet_erase_max hL hmax
  let hsub : ((L.erase μ : Finset (Weight m)) : Set (Weight m)) ⊆ (L : Set (Weight m)) :=
    Finset.coe_subset.2 (Finset.erase_subset μ L)
  let hμS : μ ∈ (L : Set (Weight m)) := hμ
  let hmaxS : ∀ v ∈ (L : Set (Weight m)), Weight.rank v ≤ Weight.rank μ := hmax
  refine DeletionStep.ofIdeal μ (extendedBlockQuotFunctor hT r hL hL' hsub)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b h q hh
    change (if h = 0 then survivingHomDeg k (L : Set (Weight m)) a b q else ⊥) = ⊥
    exact ite_eq_right hh
  · intro a b q hq
    change survivingHomDeg k (L : Set (Weight m)) a b q = ⊥
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨⟨d, hd⟩, rfl⟩
    omega
  · intro a b hab
    change survivingHomDeg k (L : Set (Weight m)) a b 0 = ⊥
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨⟨d, hd⟩, rfl⟩
    have hd0 : d.val.degree = 0 := by omega
    obtain ⟨ha, hb⟩ := weight_eq_of_hom_degree_zero d.val hd0
    exact (hab (ha.trans hb.symm)).elim
  · intro a
    change survivingHomDeg k (L : Set (Weight m)) a a 0 ≤
      Submodule.span k {survivingId k (L : Set (Weight m)) a}
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨d, hd⟩, rfl⟩
    dsimp only
    have hd0 : d.val.degree = 0 := by omega
    have hda : d.val = identityDiagram a :=
      Subtype.ext (weight_eq_of_hom_degree_zero d.val hd0).1.symm
    have haL : a ∈ (L : Set (Weight m)) := (weight_eq_of_hom_degree_zero d.val hd0).1 ▸ d.property
    have hid : survivingId k (L : Set (Weight m)) a = Finsupp.single d 1 := by
      unfold survivingId
      rw [survivingProj_single_of_mem _ (identityDiagram a) haL]
      congr 1
      exact Subtype.ext hda.symm
    rw [← hid]
    exact Submodule.subset_span (Set.mem_singleton _)
  · intro _ _ _ _ h
    exact h
  · intro a f
    change survivingDrop k (L := (L : Set (Weight m)))
      (L' := ((L.erase μ : Finset (Weight m)) : Set (Weight m))) a μ f = 0
    ext d
    have hcontra : d.val.val = μ :=
      middle_eq_maximum_of_right hmaxS ⟨d.val, hsub d.property⟩
    exact ((Finset.mem_erase.1 d.property).1 hcontra).elim
  · have hker (a b : Weight m) (f' : SurvivingDiagram (L : Set (Weight m)) a b →₀ k)
        (hf : survivingDrop k (L := (L : Set (Weight m)))
          (L' := ((L.erase μ : Finset (Weight m)) : Set (Weight m))) a b f' = 0) :
        f' ∈ LinearMap.range ((extendedBlockQuotient hT r (L : Set (Weight m)) hL).comp a μ b).f :=
      by
      have hsupp : ∀ d ∈ f'.support, d.val.val = μ := by
        intro d hd
        by_contra hne
        have hd' : d.val.val ∈ ((L.erase μ : Finset (Weight m)) : Set (Weight m)) :=
          Finset.mem_erase.2 ⟨hne, d.property⟩
        have h0 : survivingDrop k (L := (L : Set (Weight m)))
            (L' := ((L.erase μ : Finset (Weight m)) : Set (Weight m))) a b f' ⟨d.val, hd'⟩ =
              0 := by
          rw [hf]; rfl
        have heval : survivingDrop k (L := (L : Set (Weight m)))
            (L' := ((L.erase μ : Finset (Weight m)) : Set (Weight m))) a b f' ⟨d.val, hd'⟩ =
              f' d :=
          congrArg (fun g => g d)
            (survivingProj_survivingLift (k := k) (L : Set (Weight m)) a b f')
        rw [heval] at h0
        exact (Finsupp.mem_support_iff.1 hd) h0
      have hsingle (d : SurvivingDiagram (L : Set (Weight m)) a b) (hd : d.val.val = μ) :
          Finsupp.single d (1 : k) ∈
            LinearMap.range
              ((extendedBlockQuotient hT r (L : Set (Weight m)) hL).comp a μ b).f := by
        let p := (maximumBasisEquiv hμS hmaxS).symm ⟨d.val, hd⟩
        refine ⟨Finsupp.single p.2 1 ⊗ₜ[k] Finsupp.single p.1 1, ?_⟩
        change maximumMulMap hT r (L : Set (Weight m)) a b μ
          (Finsupp.single p.1 1 ⊗ₜ[k] Finsupp.single p.2 1) = Finsupp.single d 1
        rw [maximumMulMap_tmul_single hT r hμS hmaxS p.1 p.2]
        congr 1
        apply Subtype.ext
        exact congrArg (fun x : {e : ExtendedHomDiagram a b // e.val = μ} => x.val)
          (Equiv.apply_symm_apply (maximumBasisEquiv hμS hmaxS) ⟨d.val, hd⟩)
      rw [← Finsupp.sum_single f']
      rw [Finsupp.sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hsm : Finsupp.single d (f' d) = f' d • Finsupp.single d 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsm]
      exact Submodule.smul_mem _ _ (hsingle d (hsupp d hd))
    exact fun a b f hf => hker a b f hf
  · have hinj (a c : Weight m) :
        Function.Injective
          ((extendedBlockQuotient hT r (L : Set (Weight m)) hL).comp a μ c).f := by
      rw [quotient_comp_eq_maximumMulMap]
      exact (maximumMulMap_injective hT r hμS hmaxS).comp (TensorProduct.comm k _ _).injective
    exact fun a c => hinj a c

/-- Every finite prefix-lower-set quotient of the extended block admits a maximal-idempotent
deletion sequence. -/
theorem extendedBlockQuotient_hasDeletionSequence (L : Finset (Weight m))
    (hL : IsPrefixLowerSet (L : Set (Weight m))) :
    Hochschild.HasDeletionSequence (extendedBlockQuotient hT r (L : Set (Weight m)) hL) := by
  generalize hn : L.card = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    by_cases hne : L.Nonempty
    · obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image L Weight.rank hne
      have hlt : (L.erase μ).card < n := hn ▸ Finset.card_erase_lt_of_mem hμ
      exact .step (extendedBlockDeletionStep hT r hL hμ hmax)
        (ih (L.erase μ).card hlt (L.erase μ) (isPrefixLowerSet_erase_max hL hmax) rfl)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine HasDeletionSequence.of_subsingleton fun a b =>
        ⟨fun x y => Finsupp.ext fun d => (Finset.notMem_empty d.val.val d.property).elim⟩

private theorem hasDeletionSequence_of_equiv {A B : DGCat k}
    (F : DGCat.DGFunctor A B)
    (hobj : Function.Bijective F.obj)
    (hmap : ∀ a b, Function.Injective (F.map a b).f)
    (hB : Hochschild.HasDeletionSequence B) :
    Hochschild.HasDeletionSequence A := by
  have hmap_zero {a b : A.Obj} {x : (A.Hom a b).V} (hx : (F.map a b).f x = 0) : x = 0 :=
    hmap a b (hx.trans (map_zero _).symm)
  cases hB with
  | base hdeg =>
    refine .base fun a b => eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 <| hmap_zero <|
      (Submodule.mem_bot k).1 (hdeg (F.obj a) (F.obj b) ▸ (F.map a b).deg_le 0 1 hx)
  | @step _ Q S hQ =>
    obtain ⟨μ, hμ⟩ := hobj.2 S.obj
    have hF_inj : Function.Injective F.obj := hobj.1
    refine .step
      { obj := μ
        quot := F.comp S.quot
        deg_zero_off_diag := fun a b hab => eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 <|
          hmap_zero <| (Submodule.mem_bot k).1 <|
            S.deg_zero_off_diag (F.obj a) (F.obj b) (fun h => hab (hF_inj h)) ▸
              (F.map a b).deg_le 0 0 hx
        deg_zero_diag := fun a x hx => by
          have hfx : (F.map a a).f x ∈ Submodule.span k {B.id (F.obj a)} :=
            S.deg_zero_diag (F.obj a) ((F.map a a).deg_le 0 0 hx)
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hfx
          have hsub : (F.map a a).f (x - c • A.id a) = 0 := by
            rw [map_sub, map_smul, F.map_id, hc, sub_self]
          have heq : x = c • A.id a := sub_eq_zero.1 (hmap_zero hsub)
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        deg_one_self := eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 <| hmap_zero <| by
          have hdeg1 : ∀ {b : B.Obj} (hb : b = S.obj) (g : (B.Hom b b).V),
              g ∈ (B.Hom b b).deg 0 1 → g = 0 := by
            intro b hb g hg; subst hb; exact (Submodule.mem_bot k).1 (S.deg_one_self ▸ hg)
          exact hdeg1 hμ _ ((F.map μ μ).deg_le 0 1 hx)
        quot_obj_inj := fun a b ha hb heq => hF_inj <|
          S.quot_obj_inj (F.obj a) (F.obj b)
            (fun h => ha (hF_inj (h.trans hμ.symm)))
            (fun h => hb (hF_inj (h.trans hμ.symm))) heq
        quot_kill_target := fun a q hq f hf => by
          change (S.quot.map (F.obj a) (F.obj μ)).f ((F.map a μ).f f) = 0
          have hkill : ∀ {b : B.Obj} (hb : b = S.obj) (g : (B.Hom (F.obj a) b).V),
              g ∈ (B.Hom (F.obj a) b).deg 0 q → (S.quot.map (F.obj a) b).f g = 0 := by
            intro b hb g hg; subst hb; exact S.quot_kill_target (F.obj a) q hq g hg
          exact hkill hμ _ ((F.map a μ).deg_le 0 q hf)
        quot_inj_low := fun a b ha hb q hq f hf hmap => hmap_zero <|
          S.quot_inj_low (F.obj a) (F.obj b)
            (fun h => ha (hF_inj (h.trans hμ.symm)))
            (fun h => hb (hF_inj (h.trans hμ.symm)))
            q hq ((F.map a b).f f) ((F.map a b).deg_le 0 q hf) hmap
        comp_inj := fun a c => by
          let f1 : (A.Hom a μ).deg 0 1 →ₗ[k] (B.Hom (F.obj a) (F.obj μ)).deg 0 1 :=
            ((F.map a μ).f.comp ((A.Hom a μ).deg 0 1).subtype).codRestrict _
              fun x => (F.map a μ).deg_le 0 1 x.property
          let f2 : (A.Hom μ c).deg 0 1 →ₗ[k] (B.Hom (F.obj μ) (F.obj c)).deg 0 1 :=
            ((F.map μ c).f.comp ((A.Hom μ c).deg 0 1).subtype).codRestrict _
              fun x => (F.map μ c).deg_le 0 1 x.property
          have hf1_inj : Function.Injective f1 := fun x y h =>
            Subtype.ext (hmap a μ (congrArg Subtype.val h))
          have hf2_inj : Function.Injective f2 := fun x y h =>
            Subtype.ext (hmap μ c (congrArg Subtype.val h))
          obtain ⟨l1, hl1⟩ := f1.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf1_inj)
          obtain ⟨l2, hl2⟩ := f2.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf2_inj)
          have htm_inj : Function.Injective (TensorProduct.map f1 f2) := by
            refine Function.LeftInverse.injective (g := TensorProduct.map l1 l2) fun t => ?_
            have hcomp : (TensorProduct.map l1 l2).comp (TensorProduct.map f1 f2) = LinearMap.id :=
              by rw [← TensorProduct.map_comp, hl1, hl2, TensorProduct.map_id]
            exact LinearMap.congr_fun hcomp t
          have hB_inj : Function.Injective (compThrough B (F.obj a) (F.obj μ) (F.obj c) 1 1) := by
            rw [hμ]; exact S.comp_inj (F.obj a) (F.obj c)
          have hfac : ((F.map a c).f).comp (compThrough A a μ c 1 1) =
              (compThrough B (F.obj a) (F.obj μ) (F.obj c) 1 1).comp (TensorProduct.map f1 f2) := by
            refine TensorProduct.ext' fun x y => ?_
            change (F.map a c).f (A.compL a μ c y.val x.val) =
              B.compL (F.obj a) (F.obj μ) (F.obj c) ((F.map μ c).f y.val) ((F.map a μ).f x.val)
            exact F.map_comp a μ c x.val y.val
          intro x y hxy
          have h1 := congrArg (F.map a c).f hxy
          have h2 : compThrough B (F.obj a) (F.obj μ) (F.obj c) 1 1 (TensorProduct.map f1 f2 x) =
              compThrough B (F.obj a) (F.obj μ) (F.obj c) 1 1 (TensorProduct.map f1 f2 y) := by
            simpa only [LinearMap.comp_apply] using
              (LinearMap.congr_fun hfac x).symm.trans (h1.trans (LinearMap.congr_fun hfac y))
          exact htm_inj (hB_inj h2) }
      hQ

/-- **The extended Brundan–Stroppel block `K^m_m` admits a maximal-idempotent deletion sequence**
for every arity `m : ℕ` (Brundan–Stroppel I, Theorem 4.4 & Corollary 4.5). -/
theorem extendedBlockDGCat_hasDeletionSequence :
    Hochschild.HasDeletionSequence (extendedBlockDGCat hT r) := by
  let U : Set (Weight m) := ((Finset.univ : Finset (Weight m)) : Set (Weight m))
  have huniv : IsPrefixLowerSet U :=
    fun _ _ _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  let Q := extendedBlockQuotient hT r U huniv
  have hlift_proj (a b : Weight m) (x : ExtendedHom k a b) :
      survivingLift k U a b (survivingProj k U a b x) = x := by
    have hmem := sub_survivingLift_survivingProj_mem (k := k) U x
    symm
    rw [← sub_eq_zero]
    ext d
    by_contra hne
    exact hmem d hne (Finset.mem_coe.2 (Finset.mem_univ _))
  let F : DGCat.DGFunctor (extendedBlockDGCat hT r) Q :=
    { obj := id
      map := fun (a b : Weight m) =>
        { f := survivingProj k U a b
          comm := LinearMap.ext fun _ => by
            change survivingProj k U a b 0 = 0
            exact map_zero _
          deg_le := fun h q => by
            by_cases hh : h = 0
            · subst hh; intro x hx; exact survivingProj_mem_survivingHomDeg _ hx
            · intro x hx
              change x ∈ (if h = 0 then extendedHomDeg k a b q else ⊥) at hx
              rw [ite_eq_right hh] at hx
              have hx0 : (x : ExtendedHom k a b) = 0 := (Submodule.mem_bot k).1 hx
              have h0 : survivingProj k U a b x = 0 :=
                (congrArg (survivingProj k U a b) hx0).trans (map_zero _)
              change survivingProj k U a b x ∈ (Q.Hom a b).deg h q
              rw [h0]
              exact zero_mem _ }
      map_id := fun (_ : Weight m) => rfl
      map_comp := fun (a b c : Weight m) (f : ExtendedHom k a b) (g : ExtendedHom k b c) =>
        survivingProj_projectedClosureComp hT r huniv f g }
  have hmap_inj (a b : Weight m) : Function.Injective (survivingProj k U a b) := by
    intro x y hxy
    rw [← hlift_proj a b x, ← hlift_proj a b y, hxy]
  exact hasDeletionSequence_of_equiv F Function.bijective_id (fun a b => hmap_inj a b)
    (extendedBlockQuotient_hasDeletionSequence hT r Finset.univ huniv)

end DeletionSequence

/-! ### All-arity Brundan–Stroppel bound -/

/-- **All-arity Brundan–Stroppel bound** (paper X, lines 3984–4012; Brundan–Stroppel I,
(6.7)–(6.8), Theorem 4.4, Corollary 4.5): given a field `k`, `Invertible (2 : R)`, and
`hT : Transcendental k P.teeVal`, for every arity `m : ℕ` and every reference matching
`r : Matching m`, the positive cyclic differential on the normalized matching complex
`Gl2.Annular.normalizedComplex hT r` is injective on `δ = h + q = 0, h < 0`. -/
theorem normalizedComplex_brundanStroppelBound {m : ℕ} {R k : Type} [CommRing R]
    [Invertible (2 : R)] [Field k] [Algebra k R] {P : Pigments R}
    (hT : Transcendental k P.teeVal) (r : Matching m) :
    (Gl2.Annular.normalizedComplex hT r).BrundanStroppelBound :=
  Gl2.Annular.normalizedComplex_brundanStroppelBound_of_deletionSequence hT r
    (matchingDiskToExtendedBlock hT r (cupWeight r).closure)
    (mapChains_matchingDiskToExtendedBlock_injective hT r (cupWeight r).closure)
    (extendedBlockDGCat_hasDeletionSequence hT (cupWeight r).closure)

end ExoticS4.Gl2.BrundanStroppel
