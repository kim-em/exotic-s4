/-
Functorial pushforward of strict dg trace coefficients.
Route S K.9; F l.254–266; X l.5857–5864.
-/
module

public import ExoticS4.Lib.Strict.BarPushforward

/-! # Pushforward of strict dg traces

A dg functor of seam categories pushes every bar letter forward. The coefficient
map is a map into the bimodule restricted along that functor in both variables.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat TensorProduct DirectSum

variable {k : Type} [CommRing k] {C D : DGCat k}
variable {P : Bimodule C C} {Q : Bimodule D D}
variable {F : DGFunctor C D}
variable (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))

/-- Open-tail coefficient map along the seam functor (F l.263–266). -/
abbrev pushLeft (a : C.Obj) : (P.left a).Hom (F.restrictLeft (Q.left (F.obj a))) :=
  φ.left a

/-- Pushforward of the open bar at a fixed coefficient base (F l.263–266). -/
abbrev pushTail (a : C.Obj) (n : ℕ) (b : C.Obj) :
    GComplex.Hom (barT (P.left a) n b) (barT (Q.left (F.obj a)) n (F.obj b)) :=
  F.pushBarT (pushLeft φ a) n b

/-- The right coefficient action commutes with open-tail pushforward (F l.263–266). -/
theorem pushTail_right (a b : C.Obj) (f : (C.Hom a b).V) :
    ∀ (n : ℕ) (c : C.Obj) (z : (barT (P.left b) n c).V),
      (pushTail φ a n c).f (rawRightTail P a b n c z f) =
        rawRightTail Q (F.obj a) (F.obj b) n (F.obj c) ((pushTail φ b n c).f z)
          ((F.map a b).f f)
  | 0, c, z => φ.natural_right a b c z f
  | n + 1, c, z => by
    let l := (pushTail φ a (n + 1) c).f ∘ₗ (rawRightTail P a b (n + 1) c).flip f
    let r := (rawRightTail Q (F.obj a) (F.obj b) (n + 1) (F.obj c)).flip ((F.map a b).f f) ∘ₗ
      (pushTail φ b (n + 1) c).f
    suffices h : l = r from LinearMap.congr_fun h z
    refine barStep_ext (W := barT (P.left b) n) (c := c) fun d g y => ?_
    change (pushTail φ a (n + 1) c).f
        (rawRightTail P a b (n + 1) c (barGen C (barT (P.left b) n) c d g y) f) =
      rawRightTail Q (F.obj a) (F.obj b) (n + 1) (F.obj c)
        ((pushTail φ b (n + 1) c).f (barGen C (barT (P.left b) n) c d g y)) ((F.map a b).f f)
    rw [rawRightTail_gen, F.pushBarT_gen, F.pushBarT_gen, rawRightTail_gen, pushTail_right]

/-- The cyclic rotation is natural under pushforward of the arrow and the tail (F l.263–266). -/
theorem pushTail_rotate (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V)
    (x : (barT (P.left a) n b).V) :
    (pushTail φ b n b).f (rawRotate P n a b (f ⊗ₜ[k] x)) =
      rawRotate Q n (F.obj a) (F.obj b) ((F.map b a).f f ⊗ₜ[k] (pushTail φ a n b).f x) := by
  have hright : (pushTail φ b n b).f ∘ₗ TensorProduct.lift (rawRightTail P b a n b) =
      TensorProduct.lift (rawRightTail Q (F.obj b) (F.obj a) n (F.obj b)) ∘ₗ
        TensorProduct.map (pushTail φ a n b).f (F.map b a).f :=
    TensorProduct.ext' fun y g => pushTail_right φ b a g n b y
  have hswap := LinearMap.congr_fun (GComplex.koszul_natural (F.map b a) (pushTail φ a n b))
    (f ⊗ₜ[k] x)
  exact (LinearMap.congr_fun hright (GComplex.koszul (C.Hom b a) (barT (P.left a) n b)
    (f ⊗ₜ[k] x))).trans (congrArg
      (TensorProduct.lift (rawRightTail Q (F.obj b) (F.obj a) n (F.obj b))) hswap.symm)

/-- Push one raw cyclic layer along a functor of seam categories (F l.263–266). -/
def pushRawLayer (n : ℕ) : GComplex.Hom (rawLayerComplex P n) (rawLayerComplex Q n) :=
  GComplex.sumLiftHom fun a => (GComplex.sumInclHom (fun b => barT (Q.left b) n b) (F.obj a)).comp
    (pushTail φ a n a)

theorem pushRawLayer_incl (n : ℕ) (a : C.Obj) (x : (barT (P.left a) n a).V) :
    (pushRawLayer φ n).f (GComplex.sumIncl (fun a => barT (P.left a) n a) a x) =
      GComplex.sumIncl (fun b => barT (Q.left b) n b) (F.obj a) ((pushTail φ a n a).f x) :=
  GComplex.sumLiftHom_incl (A := fun a => barT (P.left a) n a) _ a x

theorem pushRawLayer_gen (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V)
    (x : (barT (P.left a) n b).V) :
    (pushRawLayer φ (n + 1)).f (rawGen P n a b f x) =
      rawGen Q n (F.obj a) (F.obj b) ((F.map b a).f f) ((pushTail φ a n b).f x) :=
  (pushRawLayer_incl φ (n + 1) a _).trans
    (congrArg (GComplex.sumIncl (fun a => barT (Q.left a) (n + 1) a) (F.obj a))
      (F.pushBarT_gen (pushLeft φ a) n a b f x))

theorem pushRawLayer_boundary (n : ℕ) :
    (pushRawLayer φ n).f ∘ₗ rawBoundaryLayer P n =
      rawBoundaryLayer Q n ∘ₗ (pushRawLayer φ (n + 1)).f := by
  refine rawPositive_ext P n fun a b f x => ?_
  change (pushRawLayer φ n).f (rawBoundaryLayer P n (rawGen P n a b f x)) =
    rawBoundaryLayer Q n ((pushRawLayer φ (n + 1)).f (rawGen P n a b f x))
  let z := rawGen Q n (F.obj a) (F.obj b) ((F.map b a).f f) ((pushTail φ a n b).f x)
  have hn : (pushRawLayer φ n).f (rawNoncyclic P n (rawGen P n a b f x)) =
      rawNoncyclic Q n z := by
    rw [rawNoncyclic_gen, pushRawLayer_incl, F.pushBarT_face, F.pushBarT_gen]
    exact (rawNoncyclic_gen Q n (F.obj a) (F.obj b) _ _).symm
  have hc : (pushRawLayer φ n).f (rawCyclic P n (rawGen P n a b f x)) =
      rawCyclic Q n z := by
    rw [rawCyclic_gen, map_neg, pushRawLayer_incl, pushTail_rotate]
    exact (rawCyclic_gen Q n (F.obj a) (F.obj b) _ _).symm
  rw [pushRawLayer_gen]
  change (pushRawLayer φ n).f (rawNoncyclic P n _ + rawCyclic P n _) =
    rawNoncyclic Q n z + rawCyclic Q n z
  rw [map_add, hn, hc]

/-- Pushforward for the direct sum with the internal differential (F l.263–266). -/
def pushRawInternal : GComplex.Hom (rawInternalComplex P) (rawInternalComplex Q) :=
  GComplex.sumLiftHom fun n => (GComplex.sumInclHom (rawLayerComplex Q) n).comp (pushRawLayer φ n)

theorem pushRawInternal_incl (n : ℕ) (z : RawLayer P n) :
    (pushRawInternal φ).f (GComplex.sumIncl (rawLayerComplex P) n z) =
      GComplex.sumIncl (rawLayerComplex Q) n ((pushRawLayer φ n).f z) :=
  GComplex.sumLiftHom_incl (A := rawLayerComplex P) _ n z

/-- Pushforward of the unnormalized Hochschild dg complex (F l.263–266). -/
def pushRaw : GComplex.Hom (rawComplex P) (rawComplex Q) where
  f := (pushRawInternal φ).f
  comm := by
    refine GComplex.sum_ext (A := rawLayerComplex P) fun n z => ?_
    change (pushRawInternal φ).f
        ((rawInternalComplex P).d (GComplex.sumIncl (rawLayerComplex P) n z) +
          rawBoundary P (GComplex.sumIncl (rawLayerComplex P) n z)) =
      (rawInternalComplex Q).d ((pushRawInternal φ).f (GComplex.sumIncl (rawLayerComplex P) n z)) +
        rawBoundary Q ((pushRawInternal φ).f (GComplex.sumIncl (rawLayerComplex P) n z))
    rw [map_add, (pushRawInternal φ).comm_apply]
    refine congrArg ((rawInternalComplex Q).d _ + ·) ?_
    rcases n with _ | n
    · rw [rawBoundary_incl_zero, map_zero, pushRawInternal_incl, rawBoundary_incl_zero]
    · rw [rawBoundary_incl_succ, pushRawInternal_incl, pushRawInternal_incl, rawBoundary_incl_succ]
      exact congrArg (GComplex.sumIncl (rawLayerComplex Q) n)
        (LinearMap.congr_fun (pushRawLayer_boundary φ n) z)
  deg_le h q _ hz := (pushRawInternal φ).deg_le h q hz

/-- Degenerate bar slots remain degenerate because the seam functor preserves identities. -/
theorem pushTail_vanishes (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj),
      VanishesOnDegenTail P a n
        (normalizeTail Q (F.obj a) n (F.obj c) ∘ₗ (pushTail φ a n c).f)
  | 0, _ => trivial
  | n + 1, c => by
    constructor
    · intro x
      change normalizeTail Q (F.obj a) (n + 1) (F.obj c)
          ((pushTail φ a (n + 1) c).f (barGen C (barT (P.left a) n) c c (C.id c) x)) = 0
      rw [F.pushBarT_gen, F.map_id, normalizeTail_gen, prepend_id]
    · intro b f
      have eq : (normalizeTail Q (F.obj a) (n + 1) (F.obj c) ∘ₗ (pushTail φ a (n + 1) c).f) ∘ₗ
          barGen C (barT (P.left a) n) c b f =
          prependLinear Q (F.obj a) n (F.obj b) (F.obj c) ((F.map b c).f f) ∘ₗ
            (normalizeTail Q (F.obj a) n (F.obj b) ∘ₗ (pushTail φ a n b).f) := by
        refine LinearMap.ext fun x => ?_
        change normalizeTail Q (F.obj a) (n + 1) (F.obj c)
            ((pushTail φ a (n + 1) c).f (barGen C (barT (P.left a) n) c b f x)) =
          prepend Q (F.obj a) n (F.obj b) (F.obj c) ((F.map b c).f f)
            (normalizeTail Q (F.obj a) n (F.obj b) ((pushTail φ a n b).f x))
        rw [F.pushBarT_gen, normalizeTail_gen]
      rw [eq]
      exact VanishesOnDegenTail.comp_left P _ (pushTail_vanishes a n b)

/-- Pushforward of a normalized open tail along a dg functor (F l.263–266). -/
def pushNormalizedTail (a : C.Obj) (n : ℕ) (c : C.Obj) :
    Tail P a n c →ₗ[k] Tail Q (F.obj a) n (F.obj c) :=
  (liftNormalizeTail P a n
    (normalizeTail Q (F.obj a) n (F.obj c) ∘ₗ (pushTail φ a n c).f)
    (pushTail_vanishes φ a n c)).val

theorem pushNormalizedTail_normalize (a : C.Obj) (n : ℕ) (c : C.Obj)
    (x : (barT (P.left a) n c).V) :
    pushNormalizedTail φ a n c (normalizeTail P a n c x) =
      normalizeTail Q (F.obj a) n (F.obj c) ((pushTail φ a n c).f x) :=
  LinearMap.congr_fun (liftNormalizeTail P a n
    (normalizeTail Q (F.obj a) n (F.obj c) ∘ₗ (pushTail φ a n c).f)
    (pushTail_vanishes φ a n c)).property x

open Classical in
/-- Pushforward of a normalized cyclic layer (F l.263–266). -/
def pushNormalizedLayer (n : ℕ) : Layer P n →ₗ[k] Layer Q n :=
  DirectSum.toModule k C.Obj (Layer Q n) fun a =>
    GComplex.sumIncl (fun b => normalizedTail Q b n b) (F.obj a) ∘ₗ
      pushNormalizedTail φ a n a

theorem pushNormalizedLayer_normalize (n : ℕ) (x : RawLayer P n) :
    pushNormalizedLayer φ n (normalizeLayer P n x) =
      normalizeLayer Q n ((pushRawLayer φ n).f x) := by
  suffices h : pushNormalizedLayer φ n ∘ₗ normalizeLayer P n =
      normalizeLayer Q n ∘ₗ (pushRawLayer φ n).f from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := fun a => barT (P.left a) n a) fun a y => ?_
  change pushNormalizedLayer φ n (normalizeLayer P n (GComplex.sumIncl
      (fun a => barT (P.left a) n a) a y)) =
    normalizeLayer Q n ((pushRawLayer φ n).f
      (GComplex.sumIncl (fun a => barT (P.left a) n a) a y))
  rw [normalizeLayer_incl, pushRawLayer_incl, normalizeLayer_incl]
  classical
  let lift : (⨁ b : C.Obj, Tail P b n b) →ₗ[k] Layer Q n :=
    DirectSum.toModule k C.Obj (Layer Q n) fun b =>
      GComplex.sumIncl (fun d => normalizedTail Q d n d) (F.obj b) ∘ₗ
        pushNormalizedTail φ b n b
  change lift (DirectSum.lof k C.Obj (fun b => Tail P b n b) a (normalizeTail P a n a y)) = _
  dsimp only [lift]
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]
  exact congrArg (GComplex.sumIncl (fun d => normalizedTail Q d n d) (F.obj a))
    (pushNormalizedTail_normalize φ a n a y)

/-- Pushforward on the underlying normalized cyclic chains (F l.263–266). -/
def pushNormalized : Chains P →ₗ[k] Chains Q :=
  DirectSum.toModule k ℕ (Chains Q) fun n =>
    GComplex.sumIncl (layerComplex Q) n ∘ₗ pushNormalizedLayer φ n

theorem pushNormalized_normalize (x : RawChains P) :
    pushNormalized φ (normalize P x) = normalize Q ((pushRaw φ).f x) := by
  suffices h : pushNormalized φ ∘ₗ normalize P = normalize Q ∘ₗ (pushRaw φ).f from
    LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := rawLayerComplex P) fun n y => ?_
  change pushNormalized φ (normalize P (GComplex.sumIncl (rawLayerComplex P) n y)) =
    normalize Q ((pushRawInternal φ).f (GComplex.sumIncl (rawLayerComplex P) n y))
  rw [normalize_incl, pushRawInternal_incl, normalize_incl]
  have h := lof_dec_irrel (k := k) (N := Layer P)
    (fun i j => Classical.propDecidable (i = j)) instDecidableEqNat n (normalizeLayer P n y)
  rw [show GComplex.sumIncl (layerComplex P) n (normalizeLayer P n y) =
    DirectSum.lof k ℕ (Layer P) n (normalizeLayer P n y) from h]
  let lift : (⨁ j : ℕ, Layer P j) →ₗ[k] Chains Q :=
    DirectSum.toModule k ℕ (Chains Q) fun j =>
      GComplex.sumIncl (layerComplex Q) j ∘ₗ pushNormalizedLayer φ j
  change lift (DirectSum.lof k ℕ (Layer P) n (normalizeLayer P n y)) = _
  dsimp only [lift]
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]
  exact congrArg (GComplex.sumIncl (layerComplex Q) n) (pushNormalizedLayer_normalize φ n y)

/-- Pushforward of the normalized Hochschild dg complex (F l.263–266). -/
def pushHom : GComplex.Hom (complex P) (complex Q) where
  f := pushNormalized φ
  comm := by
    refine LinearMap.ext ((normalize_surjective P).forall.2 fun x => ?_)
    change pushNormalized φ ((complex P).d (normalize P x)) =
      (complex Q).d (pushNormalized φ (normalize P x))
    have hp : normalize P ((rawComplex P).d x) = (complex P).d (normalize P x) :=
      (normalizeChainHom P).comm_apply x
    have hq : normalize Q ((rawComplex Q).d ((pushRaw φ).f x)) =
        (complex Q).d (normalize Q ((pushRaw φ).f x)) :=
      (normalizeChainHom Q).comm_apply ((pushRaw φ).f x)
    exact (congrArg (pushNormalized φ) hp.symm).trans
      ((pushNormalized_normalize φ _).trans
        ((congrArg (normalize Q) ((pushRaw φ).comm_apply x)).trans
          (hq.trans (congrArg (complex Q).d (pushNormalized_normalize φ x).symm))))
  deg_le h q _ hx := by
    obtain ⟨z, hz, rfl⟩ :=
      (normalizeInternalHom P).surjective_deg (normalizeInternalHom_surjective P) hx
    change pushNormalized φ (normalize P z) ∈ (complex Q).deg h q
    rw [pushNormalized_normalize]
    exact (normalizeChainHom Q).deg_le h q ((pushRaw φ).deg_le h q hz)

/-- Length-zero insertion is natural in the seam functor and the coefficient map (F l.265). -/
theorem pushHom_insertZero (a : C.Obj) (x : (P.obj a a).V) :
    (pushHom φ).f (insertZero P a x) =
      insertZero Q (F.obj a) ((φ.app a a).f x) := by
  let z := GComplex.sumIncl (rawLayerComplex P) 0
    (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x)
  have hz : normalize P z = insertZero P a x := by
    change normalize P (GComplex.sumIncl (rawLayerComplex P) 0
      (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x)) = _
    rw [normalize_incl, normalizeLayer_incl, insertZero_eq_sumIncl]
    rfl
  change pushNormalized φ (insertZero P a x) = _
  rw [← hz, pushNormalized_normalize]
  change normalize Q ((pushRawInternal φ).f (GComplex.sumIncl (rawLayerComplex P) 0
    (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x))) = _
  rw [pushRawInternal_incl, pushRawLayer_incl, normalize_incl, normalizeLayer_incl,
    insertZero_eq_sumIncl]
  rfl

/-- The marked length-one chain uses the placed bar arrow and the placed
chamber coefficient (F l.263–266, 430–438). -/
theorem pushHom_insertOne (a b : C.Obj) (f : (C.Hom b a).V) (x : (P.obj a b).V) :
    (pushHom φ).f (insertOne P a b f x) =
      insertOne Q (F.obj a) (F.obj b) ((F.map b a).f f) ((φ.app a b).f x) := by
  change pushNormalized φ (insertOne P a b f x) = _
  rw [← show normalize P (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f x)) =
    insertOne P a b f x from
      (normalize_incl P 1 _).trans
        (congrArg (GComplex.sumIncl (layerComplex P) 1) (normalizeLayer_rawGen P 0 a b f x)),
    pushNormalized_normalize]
  change normalize Q ((pushRawInternal φ).f
    (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f x))) = _
  rw [pushRawInternal_incl, pushRawLayer_gen, normalize_incl, normalizeLayer_rawGen]
  rfl

/-- On the marked mixed cut, the even dot letter and the odd lower block
have the two placed faces `0` and `Xl` in suspended-letter-first order.
The signed boundary is their difference
(F l.263–266, 430–438; X l.4413–4425). -/
theorem boundary_placedBeadWord (a : C.Obj)
    {g : (C.Hom a a).V} {l Xl : (P.obj a a).V}
    (hg : g ∈ (C.Hom a a).deg 0 2) (hl : l ∈ (P.obj a a).deg 1 (-2))
    (hLeft : (P.left a).actL a a g l = 0) (hRight : (P.right a).actR a a l g = Xl) :
    boundary Q ((pushHom φ).f (insertOne P a a g l)) =
      -insertZero Q (F.obj a) ((φ.app a a).f Xl) := by
  rw [pushHom_insertOne, boundary_insertOne Q (F.obj a) (F.obj a)
    ((F.map a a).map_mem_deg hg) ((φ.app a a).map_mem_deg hl)]
  erw [← φ.natural_left a a a g l, ← φ.natural_right a a a l g]
  change (P.act a a a).f (g ⊗ₜ[k] l) = 0 at hLeft
  change ((P.right a).act a a).f (l ⊗ₜ[k] g) = Xl at hRight
  simp only [hLeft, hRight, map_zero, zero_mul, Int.negOnePow_zero, Units.val_one,
    one_smul, zero_sub]

/-- The identity coefficient map over the identity seam functor. -/
def idPushCoefficient (P : Bimodule C C) :
    Bimodule.Hom P ((P.restrictSource (DGFunctor.id C)).restrictTarget (DGFunctor.id C)) where
  app a b := GComplex.Hom.id (P.obj a b)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Composite of two coefficient maps over composable functors of seam categories. -/
def compPushCoefficient {E : DGCat k} {R : Bimodule E E} {G : DGFunctor D E}
    (ψ : Bimodule.Hom Q ((R.restrictSource G).restrictTarget G)) :
    Bimodule.Hom P
      ((R.restrictSource (G.compFunctor F)).restrictTarget (G.compFunctor F)) where
  app a b := (ψ.app (F.obj a) (F.obj b)).comp (φ.app a b)
  natural_right a b d x f :=
    (congrArg (ψ.app (F.obj a) (F.obj d)).f (φ.natural_right a b d x f)).trans
      (ψ.natural_right (F.obj a) (F.obj b) (F.obj d) ((φ.app b d).f x) ((F.map a b).f f))
  natural_left c d e g x :=
    (congrArg (ψ.app (F.obj c) (F.obj e)).f (φ.natural_left c d e g x)).trans
      (ψ.natural_left (F.obj c) (F.obj d) (F.obj e) ((F.map d e).f g) ((φ.app c d).f x))

private theorem pushRaw_id (P : Bimodule C C) :
    (pushRaw (idPushCoefficient P)).f = LinearMap.id := by
  refine GComplex.sum_ext (A := rawLayerComplex P) fun n x => ?_
  change (pushRawInternal (idPushCoefficient P)).f (GComplex.sumIncl (rawLayerComplex P) n x) = _
  rw [pushRawInternal_incl]
  refine congrArg (GComplex.sumIncl (rawLayerComplex P) n) ?_
  refine LinearMap.congr_fun (GComplex.sum_ext (A := fun a => barT (P.left a) n a)
    (f := (pushRawLayer (idPushCoefficient P) n).f) (g := LinearMap.id) fun a y => ?_) x
  rw [pushRawLayer_incl]
  exact congrArg (GComplex.sumIncl (fun a => barT (P.left a) n a) a)
    (DGFunctor.pushBarT_id (P.left a) n a y)

private theorem pushRaw_comp {E : DGCat k} {R : Bimodule E E} {G : DGFunctor D E}
    (ψ : Bimodule.Hom Q ((R.restrictSource G).restrictTarget G)) :
    (pushRaw (compPushCoefficient φ ψ)).f = (pushRaw ψ).f ∘ₗ (pushRaw φ).f := by
  refine GComplex.sum_ext (A := rawLayerComplex P) fun n x => ?_
  change (pushRawInternal (compPushCoefficient φ ψ)).f (GComplex.sumIncl (rawLayerComplex P) n x) =
    (pushRawInternal ψ).f ((pushRawInternal φ).f (GComplex.sumIncl (rawLayerComplex P) n x))
  rw [pushRawInternal_incl, pushRawInternal_incl, pushRawInternal_incl]
  refine congrArg (GComplex.sumIncl (rawLayerComplex R) n) ?_
  refine LinearMap.congr_fun (GComplex.sum_ext (A := fun a => barT (P.left a) n a)
    (f := (pushRawLayer (compPushCoefficient φ ψ) n).f)
    (g := (pushRawLayer ψ n).f ∘ₗ (pushRawLayer φ n).f) fun a y => ?_) x
  change (pushRawLayer (compPushCoefficient φ ψ) n).f (GComplex.sumIncl
      (fun a => barT (P.left a) n a) a y) =
    (pushRawLayer ψ n).f ((pushRawLayer φ n).f (GComplex.sumIncl
      (fun a => barT (P.left a) n a) a y))
  rw [pushRawLayer_incl, pushRawLayer_incl, pushRawLayer_incl]
  exact congrArg (GComplex.sumIncl (fun a => barT (R.left a) n a) (G.obj (F.obj a)))
    (DGFunctor.pushBarT_comp F G (pushLeft φ a) (pushLeft ψ (F.obj a)) n a y).symm

@[simp] theorem pushHom_id (P : Bimodule C C) :
    pushHom (idPushCoefficient P) = GComplex.Hom.id (complex P) := by
  refine GComplex.Hom.ext (LinearMap.ext ((normalize_surjective P).forall.2 fun x => ?_))
  change pushNormalized (idPushCoefficient P) (normalize P x) = normalize P x
  rw [pushNormalized_normalize, pushRaw_id, LinearMap.id_apply]

@[simp] theorem pushHom_comp {E : DGCat k} {R : Bimodule E E} {G : DGFunctor D E}
    (ψ : Bimodule.Hom Q ((R.restrictSource G).restrictTarget G)) :
    pushHom (compPushCoefficient φ ψ) = (pushHom ψ).comp (pushHom φ) := by
  refine GComplex.Hom.ext (LinearMap.ext ((normalize_surjective P).forall.2 fun x => ?_))
  change pushNormalized (compPushCoefficient φ ψ) (normalize P x) =
    pushNormalized ψ (pushNormalized φ (normalize P x))
  rw [pushNormalized_normalize, pushNormalized_normalize, pushNormalized_normalize, pushRaw_comp]
  rfl

end ExoticS4.Strict.Trace
