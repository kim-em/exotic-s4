/-
Normalization of cyclic shuffles.
Route S K.9; F l.214–217, 562–576.
-/
module

public import ExoticS4.Lib.Strict.TraceShuffle
public import ExoticS4.Lib.Strict.TraceComplex

/-!
# Shuffle on reduced cyclic bar slots

Coordinate embeddings descend to the scalar-identity quotients. The recursion
on the normalized tails then uses the same Koszul symmetry as the raw shuffle.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A chain map preserving both subcomplexes descends to their quotient complexes. -/
def Hom.mapQuotient (f : Hom A B) (S : A.Subcomplex) (T : B.Subcomplex)
    (h : S.carrier ≤ T.carrier.comap f.f) : Hom S.quotient T.quotient where
  f := S.carrier.mapQ T.carrier f.f h
  comm := by
    refine LinearMap.ext (S.carrier.mkQ_surjective.forall.2 fun x => ?_)
    change T.carrier.mkQ (f.f (A.d x)) = T.carrier.mkQ (B.d (f.f x))
    exact congrArg T.carrier.mkQ (f.comm_apply x)
  deg_le a b y hy := by
    obtain ⟨x, hx, rfl⟩ := S.quotientMap.surjective_deg S.carrier.mkQ_surjective hy
    exact T.quotientMap.deg_le _ _ (f.deg_le _ _ hx)

end ExoticS4.GComplex

namespace ExoticS4.Strict.Trace

open DGCat GComplex TensorProduct BarShuffle

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- A dg functor descends on a single reduced arrow slot. -/
def mapReduced (F : DGFunctor C D) (a b : C.Obj) :
    Hom (reducedComplex C a b) (reducedComplex D (F.obj a) (F.obj b)) :=
  (F.map a b).mapQuotient (identitiesSubcomplex C a b)
    (identitiesSubcomplex D (F.obj a) (F.obj b)) (Submodule.span_le.2 fun u hu => by
      rcases hu with ⟨rfl, rfl⟩
      change (F.map a a).f (C.id a) ∈ identities D (F.obj a) (F.obj a)
      rw [F.map_id]
      exact Submodule.subset_span ⟨rfl, rfl⟩)

theorem mapReduced_reduce (F : DGFunctor C D) (a b : C.Obj) (f : (C.Hom a b).V) :
    (mapReduced F a b).f (reduce C a b f) = reduce D (F.obj a) (F.obj b) ((F.map a b).f f) := rfl

variable (P : Bimodule C C) (Q : Bimodule D D)

/-- Normalization with target the recursive graded tail. -/
def gradedNormalize (a : C.Obj) (n : ℕ) (c : C.Obj) :
    Hom (barT (P.left a) n c) (tailComplex P a n c) :=
  ((tailComplex P a n c).transportInv (tailEquiv P a n c)).comp (normalizeTailHom P a n c)

theorem gradedNormalize_gen (a : C.Obj) (n : ℕ) (c d : C.Obj) (f : (C.Hom d c).V)
    (x : (barT (P.left a) n d).V) :
    (gradedNormalize P a (n + 1) c).f (barGen C (barT (P.left a) n) c d f x) =
      sumIncl (fun b => ((reducedComplex C b c).shift).tensor (tailComplex P a n b)) d
        (reduce C d c f ⊗ₜ[k] (gradedNormalize P a n d).f x) := by
  apply (tailEquiv P a (n + 1) c).injective
  change (tailEquiv P a (n + 1) c) ((tailEquiv P a (n + 1) c).symm
      (normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c d f x))) = _
  rw [LinearEquiv.apply_symm_apply, normalizeTail_gen, tailEquiv_gen]
  exact (congrArg (prepend P a n d c f) ((tailEquiv P a n d).apply_symm_apply _)).symm

/-- Direct sum of the reduced open tails over all bar lengths. -/
abbrev reducedTailTotal (a c : C.Obj) : GComplex k := GComplex.sum ℕ (fun n => tailComplex P a n c)

/-- Apply normalization at each length of an open bar tail. -/
def gradedNormalizeTotal (a c : C.Obj) :
    Hom (barTailInternal (P.left a) c) (reducedTailTotal P a c) :=
  sumLiftHom fun n => (sumInclHom (fun i => tailComplex P a i c) n).comp (gradedNormalize P a n c)

theorem gradedNormalizeTotal_incl (a c : C.Obj) (n : ℕ) (x : (barT (P.left a) n c).V) :
    (gradedNormalizeTotal P a c).f (barTailIncl (P.left a) c n x) =
      sumIncl (fun i => tailComplex P a i c) n ((gradedNormalize P a n c).f x) :=
  sumLiftHom_incl (fun n => (sumInclHom (fun i => tailComplex P a i c) n).comp
    (gradedNormalize P a n c)) n x

/-- Prepend a reduced arrow to each length of a reduced tail. -/
def prependReducedHom (a c d : C.Obj) :
    Hom (((reducedComplex C d c).shift).tensor (reducedTailTotal P a d))
      (reducedTailTotal P a c) :=
  (sumLiftHom fun n =>
    (sumInclHom (fun i => tailComplex P a i c) (n + 1)).comp
      (sumInclHom (fun b => ((reducedComplex C b c).shift).tensor (tailComplex P a n b)) d)).comp
    (tensorSumRightHom ((reducedComplex C d c).shift) (fun n => tailComplex P a n d))

theorem prependReducedHom_incl (a c d : C.Obj) (n : ℕ) (f : Reduced C d c)
    (x : (tailComplex P a n d).V) :
    (prependReducedHom P a c d).f (f ⊗ₜ[k] sumIncl (fun i => tailComplex P a i d) n x) =
      sumIncl (fun i => tailComplex P a i c) (n + 1)
        (sumIncl (fun b => ((reducedComplex C b c).shift).tensor (tailComplex P a n b)) d
          (f ⊗ₜ[k] x)) := by
  let part (n : ℕ) :=
    (sumInclHom (fun i => tailComplex P a i c) (n + 1)).comp
      (sumInclHom (fun b => ((reducedComplex C b c).shift).tensor (tailComplex P a n b)) d)
  change (sumLiftHom part).f
    (tensorSumRight ((reducedComplex C d c).shift) (fun n => tailComplex P a n d)
      (f ⊗ₜ[k] sumIncl (fun i => tailComplex P a i d) n x)) = _
  rw [tensorSumRight_tmul_incl, sumLiftHom_incl]
  rfl

theorem gradedNormalizeTotal_prepend (a c d : C.Obj) (f : (C.Hom d c).V)
    (x : (barTailInternal (P.left a) d).V) :
    (gradedNormalizeTotal P a c).f (tailPrepend (P.left a) c d f x) =
      (prependReducedHom P a c d).f (reduce C d c f ⊗ₜ[k] (gradedNormalizeTotal P a d).f x) := by
  let l := (gradedNormalizeTotal P a c).f ∘ₗ tailPrepend (P.left a) c d f
  let r := (prependReducedHom P a c d).f ∘ₗ
    TensorProduct.mk k (Reduced C d c) (reducedTailTotal P a d).V (reduce C d c f) ∘ₗ
    (gradedNormalizeTotal P a d).f
  suffices h : l = r from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := fun n => barT (P.left a) n d) fun n v => ?_
  change (gradedNormalizeTotal P a c).f
      (tailPrepend (P.left a) c d f (barTailIncl (P.left a) d n v)) =
    (prependReducedHom P a c d).f
      (reduce C d c f ⊗ₜ[k] (gradedNormalizeTotal P a d).f (barTailIncl (P.left a) d n v))
  rw [tailPrepend_incl, gradedNormalizeTotal_incl, gradedNormalizeTotal_incl,
    gradedNormalize_gen, prependReducedHom_incl]

/-- Summand of a positive-length reduced tail with prescribed next object. -/
abbrev reducedSummand (a c : C.Obj) (r : ℕ) (c' : C.Obj) : GComplex k :=
  ((reducedComplex C c' c).shift).tensor (tailComplex P a r c')

/-- Take the leading reduced arrow from the left coordinate. -/
def reducedEzLeft (a : C.Obj) (b : D.Obj) (r s : ℕ) (c : C.Obj) (d : D.Obj)
    (ih : ∀ c', Hom ((tailComplex P a r c').tensor (tailComplex Q b s d))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c', d))) :
    Hom ((tailComplex P a (r + 1) c).tensor (tailComplex Q b s d))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c, d)) :=
  (sumLiftHom fun c' => (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (c', d)).comp
    ((((mapReduced (inrFunctor C D d) c' c).shiftMap).tensorMap (ih c')).comp
      (GComplex.tensorAssoc ((reducedComplex C c' c).shift) (tailComplex P a r c')
        (tailComplex Q b s d)))).comp
    (tensorSumLeftHom (reducedSummand P a c r) (tailComplex Q b s d))

theorem reducedEzLeft_tmul (a c c' : C.Obj) (b d : D.Obj) (r s : ℕ)
    (ih : ∀ c', Hom ((tailComplex P a r c').tensor (tailComplex Q b s d))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c', d)))
    (f : Reduced C c' c) (x : (tailComplex P a r c').V) (y : (tailComplex Q b s d).V) :
    (reducedEzLeft P Q a b r s c d ih).f
        (sumIncl (reducedSummand P a c r) c' (f ⊗ₜ[k] x) ⊗ₜ[k] y) =
      (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (c', d)).f
        ((mapReduced (inrFunctor C D d) c' c).f f ⊗ₜ[k] (ih c').f (x ⊗ₜ[k] y)) := by
  let F (e : C.Obj) := (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (e, d)).comp
    ((((mapReduced (inrFunctor C D d) e c).shiftMap).tensorMap (ih e)).comp
      (GComplex.tensorAssoc ((reducedComplex C e c).shift) (tailComplex P a r e)
        (tailComplex Q b s d)))
  change (sumLiftHom F).f (tensorSumLeft (reducedSummand P a c r) (tailComplex Q b s d)
    (sumIncl (reducedSummand P a c r) c' (f ⊗ₜ[k] x) ⊗ₜ[k] y)) = _
  rw [tensorSumLeft_incl_tmul, sumLiftHom_incl]
  rfl

/-- Move the leading reduced arrow from the right coordinate across the left tail. -/
def reducedEzRight (a : C.Obj) (b : D.Obj) (r s : ℕ) (c : C.Obj) (d : D.Obj)
    (ih : ∀ d', Hom ((tailComplex P a r c).tensor (tailComplex Q b s d'))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c, d'))) :
    Hom ((tailComplex P a r c).tensor (tailComplex Q b (s + 1) d))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c, d)) :=
  (sumLiftHom fun d' =>
    let X := tailComplex P a r c
    let Y := (reducedComplex D d' d).shift
    let Z := tailComplex Q b s d'
    (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (c, d')).comp
      ((((mapReduced (inlFunctor C D c) d' d).shiftMap).tensorMap (ih d')).comp
        ((GComplex.tensorAssoc Y X Z).comp
          (((GComplex.koszulHom X Y).tensorMap (Hom.id Z)).comp
            (GComplex.tensorAssocInv X Y Z))))).comp
    (tensorSumRightHom (tailComplex P a r c) (reducedSummand Q b d s))

theorem reducedEzRight_tmul (a c : C.Obj) (b d d' : D.Obj) (r s : ℕ)
    (ih : ∀ d', Hom ((tailComplex P a r c).tensor (tailComplex Q b s d'))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c, d')))
    {f : Reduced D d' d} {x : (tailComplex P a r c).V} (y : (tailComplex Q b s d').V)
    {hx qx hf qf : ℤ} (hx_mem : x ∈ (tailComplex P a r c).deg hx qx)
    (hf_mem : f ∈ ((reducedComplex D d' d).shift).deg hf qf) :
    (reducedEzRight P Q a b r s c d ih).f
        (x ⊗ₜ[k] sumIncl (reducedSummand Q b d s) d' (f ⊗ₜ[k] y)) =
      (Int.negOnePow (hx * hf) : ℤ) • (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (c, d')).f
        ((mapReduced (inlFunctor C D c) d' d).f f ⊗ₜ[k] (ih d').f (x ⊗ₜ[k] y)) := by
  let X := tailComplex P a r c
  let F (e : D.Obj) :=
    let Y := (reducedComplex D e d).shift
    let Z := tailComplex Q b s e
    (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (c, e)).comp
      ((((mapReduced (inlFunctor C D c) e d).shiftMap).tensorMap (ih e)).comp
        ((GComplex.tensorAssoc Y X Z).comp
          (((GComplex.koszulHom X Y).tensorMap (Hom.id Z)).comp (GComplex.tensorAssocInv X Y Z))))
  change (sumLiftHom F).f (tensorSumRight X (reducedSummand Q b d s)
    (x ⊗ₜ[k] sumIncl (reducedSummand Q b d s) d' (f ⊗ₜ[k] y))) = _
  rw [tensorSumRight_tmul_incl, sumLiftHom_incl]
  let Y := (reducedComplex D d' d).shift
  let Z := tailComplex Q b s d'
  let M := (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (c, d')).f ∘ₗ
    TensorProduct.map (mapReduced (inlFunctor C D c) d' d).f (ih d').f ∘ₗ
    (GComplex.tensorAssoc Y X Z).f ∘ₗ (TensorProduct.mk k (Y.tensor X).V Z.V).flip y
  exact (congrArg M (GComplex.koszul_tmul X Y hx_mem hf_mem)).trans (map_zsmul M _ _)

/-- External shuffle using the reduced bar slots directly. -/
def reducedEz (a : C.Obj) (b : D.Obj) : ∀ (r s : ℕ) (c : C.Obj) (d : D.Obj),
    Hom ((tailComplex P a r c).tensor (tailComplex Q b s d))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c, d))
  | 0, 0, c, d => sumInclHom (fun n => tailComplex (P.boxtimes Q) (a, b) n (c, d)) 0
  | r + 1, 0, c, d => reducedEzLeft P Q a b r 0 c d (fun c' => reducedEz a b r 0 c' d)
  | 0, s + 1, c, d => reducedEzRight P Q a b 0 s c d (fun d' => reducedEz a b 0 s c d')
  | r + 1, s + 1, c, d =>
    (reducedEzLeft P Q a b r (s + 1) c d (fun c' => reducedEz a b r (s + 1) c' d)).add
      (reducedEzRight P Q a b (r + 1) s c d (fun d' => reducedEz a b (r + 1) s c d'))

private theorem normalization_ezLeft (a c : C.Obj) (b d : D.Obj) (r s : ℕ)
    (F : ∀ c', Hom ((barT (P.left a) r c').tensor (barT (Q.left b) s d))
      (barTailInternal ((P.left a).boxtimes (Q.left b)) (c', d)))
    (G : ∀ c', Hom ((tailComplex P a r c').tensor (tailComplex Q b s d))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c', d)))
    (h : ∀ c' x y, (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c', d)).f ((F c').f (x ⊗ₜ[k] y)) =
      (G c').f ((gradedNormalize P a r c').f x ⊗ₜ[k] (gradedNormalize Q b s d).f y))
    (x : (barT (P.left a) (r + 1) c).V) (y : (barT (Q.left b) s d).V) :
    (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c, d)).f
        ((ezStepL (P.left a) (Q.left b) r s c d F).f (x ⊗ₜ[k] y)) =
      (reducedEzLeft P Q a b r s c d G).f
        ((gradedNormalize P a (r + 1) c).f x ⊗ₜ[k] (gradedNormalize Q b s d).f y) := by
  let L := P.left a
  let K := Q.left b
  let z := (gradedNormalize Q b s d).f y
  let l := (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c, d)).f ∘ₗ
    (ezStepL L K r s c d F).f ∘ₗ (TensorProduct.mk k (barT L (r + 1) c).V (barT K s d).V).flip y
  let m := (reducedEzLeft P Q a b r s c d G).f ∘ₗ
    (TensorProduct.mk k (tailComplex P a (r + 1) c).V (tailComplex Q b s d).V).flip z ∘ₗ
    (gradedNormalize P a (r + 1) c).f
  suffices eq : l = m from LinearMap.congr_fun eq x
  refine barStep_ext (W := barT L r) (c := c) fun c' f u => ?_
  change (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c, d)).f
      ((ezStepL L K r s c d F).f (barGen C (barT L r) c c' f u ⊗ₜ[k] y)) =
    (reducedEzLeft P Q a b r s c d G).f
      ((gradedNormalize P a (r + 1) c).f (barGen C (barT L r) c c' f u) ⊗ₜ[k] z)
  rw [ezStepL_tmul, gradedNormalize_gen, reducedEzLeft_tmul, mapReduced_reduce]
  refine (gradedNormalizeTotal_prepend (P.boxtimes Q) (a, b) (c, d) (c', d)
    (f ⊗ₜ[k] D.id d) _).trans ?_
  exact congrArg (fun w => (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (c', d)).f
    (reduce (C.tensor D) (c', d) (c, d) (f ⊗ₜ[k] D.id d) ⊗ₜ[k] w)) (h c' u y)

private theorem normalization_ezRight (a c : C.Obj) (b d : D.Obj) (r s : ℕ)
    (F : ∀ d', Hom ((barT (P.left a) r c).tensor (barT (Q.left b) s d'))
      (barTailInternal ((P.left a).boxtimes (Q.left b)) (c, d')))
    (G : ∀ d', Hom ((tailComplex P a r c).tensor (tailComplex Q b s d'))
      (reducedTailTotal (P.boxtimes Q) (a, b) (c, d')))
    (h : ∀ d' x y, (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c, d')).f ((F d').f (x ⊗ₜ[k] y)) =
      (G d').f ((gradedNormalize P a r c).f x ⊗ₜ[k] (gradedNormalize Q b s d').f y))
    (x : (barT (P.left a) r c).V) (y : (barT (Q.left b) (s + 1) d).V) :
    (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c, d)).f
        ((ezStepR (P.left a) (Q.left b) r s c d F).f (x ⊗ₜ[k] y)) =
      (reducedEzRight P Q a b r s c d G).f
        ((gradedNormalize P a r c).f x ⊗ₜ[k] (gradedNormalize Q b (s + 1) d).f y) := by
  let L := P.left a
  let K := Q.left b
  let l := (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c, d)).f ∘ₗ (ezStepR L K r s c d F).f
  let m := (reducedEzRight P Q a b r s c d G).f ∘ₗ
    TensorProduct.map (gradedNormalize P a r c).f (gradedNormalize Q b (s + 1) d).f
  suffices eq : l = m from LinearMap.congr_fun eq (x ⊗ₜ[k] y)
  refine GComplex.tensor_hom_ext (barT L r c) (barT K (s + 1) d) fun hx qx hy qy u v hu hv => ?_
  let l' := l ∘ₗ TensorProduct.mk k (barT L r c).V (barT K (s + 1) d).V u
  let m' := m ∘ₗ TensorProduct.mk k (barT L r c).V (barT K (s + 1) d).V u
  refine (barStep_deg_le (W := barT K s) (S := LinearMap.eqLocus l' m')
    fun d' hf qf f v' hf_mem _ => ?_) hv
  have hNormX := (gradedNormalize P a r c).deg_le _ _ hu
  have hNormF : reduce D d' d f ∈ ((reducedComplex D d' d).shift).deg hf qf :=
    ((reduceHom D d' d).shiftMap).deg_le hf qf
      (show f ∈ ((D.Hom d' d).shift).deg hf qf from hf_mem)
  change (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c, d)).f
      ((ezStepR L K r s c d F).f (u ⊗ₜ[k] barGen D (barT K s) d d' f v')) =
    (reducedEzRight P Q a b r s c d G).f
      ((gradedNormalize P a r c).f u ⊗ₜ[k]
        (gradedNormalize Q b (s + 1) d).f (barGen D (barT K s) d d' f v'))
  rw [ezStepR_tmul L K r s c d d' F v' hu hf_mem, map_zsmul,
    gradedNormalize_gen]
  have hr := reducedEzRight_tmul P Q a c b d d' r s G
    ((gradedNormalize Q b s d').f v') hNormX hNormF
  rw [mapReduced_reduce] at hr
  refine Eq.trans ?_ hr.symm
  have hShift : hf + 1 - 1 = hf := by omega
  rw [hShift]
  refine congrArg ((Int.negOnePow (hx * hf) : ℤ) • ·) ?_
  refine (gradedNormalizeTotal_prepend (P.boxtimes Q) (a, b) (c, d) (c, d')
    (C.id c ⊗ₜ[k] f) _).trans ?_
  exact congrArg (fun w => (prependReducedHom (P.boxtimes Q) (a, b) (c, d) (c, d')).f
    (reduce (C.tensor D) (c, d') (c, d) (C.id c ⊗ₜ[k] f) ⊗ₜ[k] w)) (h d' u v')

/-- The raw shuffle projects to the recursion on the normalized bar letters. -/
theorem gradedNormalize_ez (a : C.Obj) (b : D.Obj) :
    ∀ (r s : ℕ) (c : C.Obj) (d : D.Obj) (x : (barT (P.left a) r c).V) (y : (barT (Q.left b) s d).V),
    (gradedNormalizeTotal (P.boxtimes Q) (a, b) (c, d)).f
        ((ezInternalHom (P.left a) (Q.left b) r s c d).f (x ⊗ₜ[k] y)) =
      (reducedEz P Q a b r s c d).f
        ((gradedNormalize P a r c).f x ⊗ₜ[k] (gradedNormalize Q b s d).f y)
  | 0, 0, c, d, x, y => by
    rw [ezInternalHom, reducedEz]
    exact gradedNormalizeTotal_incl (P.boxtimes Q) (a, b) (c, d) 0 (x ⊗ₜ[k] y)
  | r + 1, 0, c, d, x, y => by
    rw [ezInternalHom, reducedEz]
    exact normalization_ezLeft P Q a c b d r 0 _ _ (fun c' => gradedNormalize_ez a b r 0 c' d) x y
  | 0, s + 1, c, d, x, y => by
    rw [ezInternalHom, reducedEz]
    exact normalization_ezRight P Q a c b d 0 s _ _ (fun d' => gradedNormalize_ez a b 0 s c d') x y
  | r + 1, s + 1, c, d, x, y => by
    rw [ezInternalHom, reducedEz]
    dsimp only [GComplex.Hom.add, LinearMap.add_apply]
    rw [map_add]
    exact congrArg₂ (· + ·)
      (normalization_ezLeft P Q a c b d r (s + 1) _ _
        (fun c' => gradedNormalize_ez a b r (s + 1) c' d) x y)
      (normalization_ezRight P Q a c b d (r + 1) s _ _
        (fun d' => gradedNormalize_ez a b (r + 1) s c d') x y)

/-- Include a graded reduced tail at one fixed cyclic base object. -/
def reducedBaseHom (a : C.Obj) : Hom (reducedTailTotal P a a) (internalComplex P) :=
  sumLiftHom fun n => (sumInclHom (layerComplex P) n).comp
    ((sumInclHom (fun b => normalizedTail P b n b) a).comp
      ((tailComplex P a n a).transportMap (tailEquiv P a n a)))

theorem reducedBaseHom_normalize (a : C.Obj) (x : (barTailInternal (P.left a) a).V) :
    (reducedBaseHom P a).f ((gradedNormalizeTotal P a a).f x) =
      normalize P ((rawBaseHom P a).f x) := by
  classical
  suffices h : (reducedBaseHom P a).f ∘ₗ (gradedNormalizeTotal P a a).f =
      normalize P ∘ₗ (rawBaseHom P a).f from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := fun n => barT (P.left a) n a) fun n v => ?_
  change (reducedBaseHom P a).f ((gradedNormalizeTotal P a a).f (barTailIncl (P.left a) a n v)) =
    normalize P ((rawBaseHom P a).f (barTailIncl (P.left a) a n v))
  rw [gradedNormalizeTotal_incl, rawBaseHom_incl, normalize_incl]
  have h := sumLiftHom_incl (fun n => (sumInclHom (layerComplex P) n).comp
    ((sumInclHom (fun b => normalizedTail P b n b) a).comp
      ((tailComplex P a n a).transportMap (tailEquiv P a n a)))) n ((gradedNormalize P a n a).f v)
  refine h.trans ?_
  refine (congrArg (fun z => sumIncl (layerComplex P) n
      (sumIncl (fun b => normalizedTail P b n b) a z))
    ((tailEquiv P a n a).apply_symm_apply (normalizeTail P a n a v))).trans ?_
  exact congrArg (sumIncl (layerComplex P) n)
    (DirectSum.lmap_lof (fun b => normalizeTail P b n b) a v).symm

/-- The normalized shuffle on the fixed-length cyclic layers. -/
def reducedShuffleLayer (r s : ℕ) :
    Hom ((layerComplex P r).tensor (layerComplex Q s)) (internalComplex (P.boxtimes Q)) :=
  tensorSumLiftHom (fun a => normalizedTail P a r a) (fun b => normalizedTail Q b s b) fun a b =>
    (reducedBaseHom (P.boxtimes Q) (a, b)).comp ((reducedEz P Q a b r s a b).comp
      (((tailComplex P a r a).transportInv (tailEquiv P a r a)).tensorMap
        ((tailComplex Q b s b).transportInv (tailEquiv Q b s b))))

/-- Normalized shuffle on the internal complexes. -/
def shuffleInternal :
    Hom ((internalComplex P).tensor (internalComplex Q)) (internalComplex (P.boxtimes Q)) :=
  tensorSumLiftHom (layerComplex P) (layerComplex Q) (reducedShuffleLayer P Q)

theorem shuffleInternal_normalize (x : RawChains P) (y : RawChains Q) :
    (shuffleInternal P Q).f (normalize P x ⊗ₜ[k] normalize Q y) =
      normalize (P.boxtimes Q) ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y)) := by
  classical
  let l := (shuffleInternal P Q).f ∘ₗ TensorProduct.map (normalize P) (normalize Q)
  let r := normalize (P.boxtimes Q) ∘ₗ (rawShuffleInternal P Q).f
  suffices h : l = r from LinearMap.congr_fun h (x ⊗ₜ[k] y)
  refine TensorProduct.ext' fun u v => ?_
  let l₁ := l ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip v
  let r₁ := r ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip v
  suffices h : l₁ = r₁ from LinearMap.congr_fun h u
  refine rawBaseHom_ext P fun a u' => ?_
  let l₂ := l ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) ((rawBaseHom P a).f u')
  let r₂ := r ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) ((rawBaseHom P a).f u')
  suffices h : l₂ = r₂ from LinearMap.congr_fun h v
  refine rawBaseHom_ext Q fun b v' => ?_
  let l₃ := l₂ ∘ₗ (rawBaseHom Q b).f
  let r₃ := r₂ ∘ₗ (rawBaseHom Q b).f
  suffices h : l₃ = r₃ from LinearMap.congr_fun h v'
  refine GComplex.sum_ext (A := fun s => barT (Q.left b) s b) fun s v₀ => ?_
  let v₁ := (rawBaseHom Q b).f (barTailIncl (Q.left b) b s v₀)
  let l₄ := l ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip v₁ ∘ₗ (rawBaseHom P a).f
  let r₄ := r ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip v₁ ∘ₗ (rawBaseHom P a).f
  suffices h : l₄ = r₄ from LinearMap.congr_fun h u'
  refine GComplex.sum_ext (A := fun r => barT (P.left a) r a) fun r u₀ => ?_
  let B := P.boxtimes Q
  let u₁ := (rawBaseHom P a).f (barTailIncl (P.left a) a r u₀)
  change (shuffleInternal P Q).f (normalize P u₁ ⊗ₜ[k] normalize Q v₁) =
    normalize B ((rawShuffleInternal P Q).f (u₁ ⊗ₜ[k] v₁))
  dsimp only [u₁, v₁]
  rw [rawBaseHom_incl, rawBaseHom_incl, rawShuffleInternal_incl, ← reducedBaseHom_normalize,
    normalize_incl, normalize_incl]
  have hP : normalizeLayer P r (sumIncl (fun a => barT (P.left a) r a) a u₀) =
      sumIncl (fun a => normalizedTail P a r a) a (normalizeTail P a r a u₀) :=
    DirectSum.lmap_lof (fun a => normalizeTail P a r a) a u₀
  have hQ : normalizeLayer Q s (sumIncl (fun b => barT (Q.left b) s b) b v₀) =
      sumIncl (fun b => normalizedTail Q b s b) b (normalizeTail Q b s b v₀) :=
    DirectSum.lmap_lof (fun b => normalizeTail Q b s b) b v₀
  rw [hP, hQ]
  refine (tensorSumLiftHom_incl (layerComplex P) (layerComplex Q) (reducedShuffleLayer P Q)
    r s _ _).trans ?_
  refine (tensorSumLiftHom_incl (fun a => normalizedTail P a r a) (fun b => normalizedTail Q b s b)
    _ a b (normalizeTail P a r a u₀) (normalizeTail Q b s b v₀)).trans ?_
  exact congrArg (reducedBaseHom B (a, b)).f (gradedNormalize_ez P Q a b r s a b u₀ v₀).symm

/-- The Eilenberg–Zilber shuffle on normalized Hochschild complexes. The same map applies to
twisted coefficients. -/
def shuffle : Hom ((complex P).tensor (complex Q)) (complex (P.boxtimes Q)) where
  f := (shuffleInternal P Q).f
  comm := TensorProduct.ext' fun x y => by
    obtain ⟨u, rfl⟩ := normalize_surjective P x
    obtain ⟨v, rfl⟩ := normalize_surjective Q y
    let F := (normalizeChainHom P).tensorMap (normalizeChainHom Q)
    let G := normalizeChainHom (P.boxtimes Q)
    let H := rawShuffle P Q
    let S := (shuffleInternal P Q).f
    have hf : S ∘ₗ F.f = G.f ∘ₗ H.f := TensorProduct.ext' (shuffleInternal_normalize P Q)
    calc S (((complex P).tensor (complex Q)).d (F.f (u ⊗ₜ[k] v))) =
          S (F.f (((rawComplex P).tensor (rawComplex Q)).d (u ⊗ₜ[k] v))) :=
        congrArg S (F.comm_apply (u ⊗ₜ[k] v)).symm
      _ = G.f (H.f (((rawComplex P).tensor (rawComplex Q)).d (u ⊗ₜ[k] v))) :=
        LinearMap.congr_fun hf _
      _ = (complex (P.boxtimes Q)).d (G.f (H.f (u ⊗ₜ[k] v))) :=
        (congrArg G.f (H.comm_apply (u ⊗ₜ[k] v))).trans (G.comm_apply (H.f (u ⊗ₜ[k] v)))
      _ = (complex (P.boxtimes Q)).d (S (F.f (u ⊗ₜ[k] v))) :=
        congrArg (complex (P.boxtimes Q)).d (LinearMap.congr_fun hf (u ⊗ₜ[k] v)).symm
  deg_le h q := (shuffleInternal P Q).deg_le h q

/-- The normalized shuffle sends a pair of length-zero coefficients to their tensor product. -/
theorem shuffle_insertZero (a : C.Obj) (b : D.Obj) (x : (P.obj a a).V) (y : (Q.obj b b).V) :
    (shuffle P Q).f (insertZero P a x ⊗ₜ[k] insertZero Q b y) =
      insertZero (P.boxtimes Q) (a, b) (x ⊗ₜ[k] y) := by
  classical
  let U := fun c => normalizedTail P c 0 c
  let V := fun d => normalizedTail Q d 0 d
  rw [insertZero_eq_sumIncl P, insertZero_eq_sumIncl Q, insertZero_eq_sumIncl (P.boxtimes Q)]
  change (shuffleInternal P Q).f
      (sumIncl (layerComplex P) 0 (sumIncl U a x) ⊗ₜ[k]
        sumIncl (layerComplex Q) 0 (sumIncl V b y)) = _
  refine (tensorSumLiftHom_incl (layerComplex P) (layerComplex Q) (reducedShuffleLayer P Q)
    0 0 _ _).trans ?_
  refine (tensorSumLiftHom_incl U V _ a b x y).trans ?_
  change (reducedBaseHom (P.boxtimes Q) (a, b)).f ((reducedEz P Q a b 0 0 a b).f (x ⊗ₜ[k] y)) = _
  rw [reducedEz]
  exact sumLiftHom_incl (fun n => (sumInclHom (layerComplex (P.boxtimes Q)) n).comp
    ((sumInclHom (fun p => normalizedTail (P.boxtimes Q) p n p) (a, b)).comp
      ((tailComplex (P.boxtimes Q) (a, b) n (a, b)).transportMap
        (tailEquiv (P.boxtimes Q) (a, b) n (a, b))))) 0 (x ⊗ₜ[k] y)

end ExoticS4.Strict.Trace
