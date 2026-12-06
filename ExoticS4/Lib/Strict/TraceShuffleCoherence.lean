/-
Naturality and associativity of cyclic shuffles.
Route S K.9; F l.263–266, 562–576.
-/
module

public import ExoticS4.Lib.Strict.TraceShuffleNormalized
public import ExoticS4.Lib.Strict.TracePushforward
public import ExoticS4.Lib.Strict.BarTensorShuffleAssoc
public import ExoticS4.Lib.Strict.BarTensorShuffleUnit

/-!
# Coherence of cyclic Hochschild shuffles

The external shuffle on a fixed pair of cyclic base objects is an open-tail
shuffle. Its naturality and associativity descend to normalized cyclic chains.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict

open DGCat TensorProduct

variable {k : Type} [CommRing k]

/-- External tensor product of cyclic coefficient maps along a pair of seam functors. -/
def Bimodule.Hom.boxtimesAlong {C D C' D' : DGCat k} {P : Bimodule C C} {Q : Bimodule D D}
    {P' : Bimodule C' C'} {Q' : Bimodule D' D'} (F : DGFunctor C C') (G : DGFunctor D D')
    (φ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom Q ((Q'.restrictSource G).restrictTarget G)) :
    Bimodule.Hom (P.boxtimes Q)
      (((P'.boxtimes Q').restrictSource (F.tensor G)).restrictTarget (F.tensor G)) where
  app a b := (φ.app a.1 b.1).tensorMap (ψ.app a.2 b.2)
  natural_right a b d x f := by
    let φR : (P.right d.1).Hom (F.restrictRight (P'.right (F.obj d.1))) := φ.right d.1
    let ψR : (Q.right d.2).Hom (G.restrictRight (Q'.right (G.obj d.2))) := ψ.right d.2
    exact (φR.boxtimes F G ψR).natural a b f x
  natural_left a b d f x := by
    let φL := Trace.pushLeft φ a.1
    let ψL := Trace.pushLeft ψ a.2
    exact (φL.boxtimes F G ψL).natural b d f x

/-- Reassociation of the external product of three cyclic coefficients. -/
def Bimodule.boxtimesAssocHom {C D E : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (R : Bimodule E E) :
    Bimodule.Hom ((P.boxtimes Q).boxtimes R)
      ((((P.boxtimes (Q.boxtimes R)).restrictSource (tensorAssocFunctor C D E)).restrictTarget
        (tensorAssocFunctor C D E))) where
  app a b := GComplex.tensorAssoc (P.obj a.1.1 b.1.1) (Q.obj a.1.2 b.1.2) (R.obj a.2 b.2)
  natural_right a b d x f :=
    (boxtimesAssocRightHom (P.right d.1.1) (Q.right d.1.2) (R.right d.2)).natural a b f x
  natural_left a b d f x :=
    (boxtimesAssocLeftHom (P.left a.1.1) (Q.left a.1.2) (R.left a.2)).natural b d f x

end ExoticS4.Strict

namespace ExoticS4.Strict.Trace

open DGCat TensorProduct BarShuffle GComplex

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Trace pushforward at one raw cyclic base is open-tail pushforward. -/
theorem pushRawInternal_base {P : Bimodule C C} {Q : Bimodule D D} {F : DGFunctor C D}
    (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))
    (a : C.Obj) (x : (barTailInternal (P.left a) a).V) :
    (pushRawInternal φ).f ((rawBaseHom P a).f x) =
      (rawBaseHom Q (F.obj a)).f ((F.pushTail (pushLeft φ a) a).f x) := by
  let l := (pushRawInternal φ).f ∘ₗ (rawBaseHom P a).f
  let r := (rawBaseHom Q (F.obj a)).f ∘ₗ (F.pushTail (pushLeft φ a) a).f
  suffices h : l = r from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := fun n => barT (P.left a) n a) fun n v => ?_
  change (pushRawInternal φ).f ((rawBaseHom P a).f (barTailIncl (P.left a) a n v)) =
    (rawBaseHom Q (F.obj a)).f ((F.pushTail (pushLeft φ a) a).f (barTailIncl (P.left a) a n v))
  rw [rawBaseHom_incl, pushRawInternal_incl, pushRawLayer_incl,
    DGFunctor.pushTail_incl, rawBaseHom_incl]

private theorem rawShuffle_natural {C' D' : DGCat k}
    {P : Bimodule C C} {Q : Bimodule D D} {P' : Bimodule C' C'} {Q' : Bimodule D' D'}
    (F : DGFunctor C C') (G : DGFunctor D D')
    (φ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom Q ((Q'.restrictSource G).restrictTarget G))
    (x : RawChains P) (y : RawChains Q) :
    (pushRawInternal (φ.boxtimesAlong F G ψ)).f ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y)) =
      (rawShuffleInternal P' Q').f ((pushRawInternal φ).f x ⊗ₜ[k] (pushRawInternal ψ).f y) := by
  let l := (pushRawInternal (φ.boxtimesAlong F G ψ)).f ∘ₗ (rawShuffleInternal P Q).f
  let r := (rawShuffleInternal P' Q').f ∘ₗ
    TensorProduct.map (pushRawInternal φ).f (pushRawInternal ψ).f
  suffices h : l = r from LinearMap.congr_fun h (x ⊗ₜ[k] y)
  refine TensorProduct.ext' fun x' y' => ?_
  let l₁ := l ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip y'
  let r₁ := r ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip y'
  suffices h : l₁ = r₁ from LinearMap.congr_fun h x'
  refine rawBaseHom_ext P fun a u => ?_
  let l₂ := l ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) ((rawBaseHom P a).f u)
  let r₂ := r ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) ((rawBaseHom P a).f u)
  suffices h : l₂ = r₂ from LinearMap.congr_fun h y'
  refine rawBaseHom_ext Q fun b v => ?_
  change (pushRawInternal (φ.boxtimesAlong F G ψ)).f ((rawShuffleInternal P Q).f
      ((rawBaseHom P a).f u ⊗ₜ[k] (rawBaseHom Q b).f v)) =
    (rawShuffleInternal P' Q').f ((pushRawInternal φ).f ((rawBaseHom P a).f u) ⊗ₜ[k]
      (pushRawInternal ψ).f ((rawBaseHom Q b).f v))
  rw [rawShuffleInternal_base, pushRawInternal_base, pushRawInternal_base, pushRawInternal_base,
    rawShuffleInternal_base]
  exact congrArg (rawBaseHom (P'.boxtimes Q') (F.obj a, G.obj b)).f
    (pushTail_ezTotal F G (pushLeft φ a) (pushLeft ψ b) a b u v)

/-- The normalized cyclic shuffle is natural under strict seam and coefficient pushforwards. -/
theorem shuffle_natural {C' D' : DGCat k}
    {P : Bimodule C C} {Q : Bimodule D D} {P' : Bimodule C' C'} {Q' : Bimodule D' D'}
    (F : DGFunctor C C') (G : DGFunctor D D')
    (φ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom Q ((Q'.restrictSource G).restrictTarget G))
    (x : (complex P).V) (y : (complex Q).V) :
    (pushHom (φ.boxtimesAlong F G ψ)).f ((shuffle P Q).f (x ⊗ₜ[k] y)) =
      (shuffle P' Q').f ((pushHom φ).f x ⊗ₜ[k] (pushHom ψ).f y) := by
  obtain ⟨u, rfl⟩ := normalize_surjective P x
  obtain ⟨v, rfl⟩ := normalize_surjective Q y
  change pushNormalized (φ.boxtimesAlong F G ψ)
      ((shuffleInternal P Q).f (normalize P u ⊗ₜ[k] normalize Q v)) =
    (shuffleInternal P' Q').f (pushNormalized φ (normalize P u) ⊗ₜ[k]
      pushNormalized ψ (normalize Q v))
  rw [shuffleInternal_normalize, pushNormalized_normalize, pushNormalized_normalize,
    pushNormalized_normalize, shuffleInternal_normalize]
  exact congrArg (normalize (P'.boxtimes Q')) (rawShuffle_natural F G φ ψ u v)

private theorem rawShuffle_assoc {E : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (R : Bimodule E E) (x : RawChains P) (y : RawChains Q) (z : RawChains R) :
    (pushRawInternal (P.boxtimesAssocHom Q R)).f
        ((rawShuffleInternal (P.boxtimes Q) R).f
          ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      (rawShuffleInternal P (Q.boxtimes R)).f
        (x ⊗ₜ[k] (rawShuffleInternal Q R).f (y ⊗ₜ[k] z)) := by
  let W := (RawChains P ⊗[k] RawChains Q) ⊗[k] RawChains R
  let A : W →ₗ[k] RawChains (P.boxtimes (Q.boxtimes R)) :=
    (pushRawInternal (P.boxtimesAssocHom Q R)).f ∘ₗ (rawShuffleInternal (P.boxtimes Q) R).f ∘ₗ
      TensorProduct.map (rawShuffleInternal P Q).f LinearMap.id
  let B : W →ₗ[k] RawChains (P.boxtimes (Q.boxtimes R)) :=
    (rawShuffleInternal P (Q.boxtimes R)).f ∘ₗ
      TensorProduct.map LinearMap.id (rawShuffleInternal Q R).f ∘ₗ
      (TensorProduct.assoc k _ _ _).toLinearMap
  suffices h : A = B from LinearMap.congr_fun h ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
  refine TensorProduct.ext' fun xy w => ?_
  let l := A ∘ₗ (TensorProduct.mk k (RawChains P ⊗[k] RawChains Q) (RawChains R)).flip w
  let r := B ∘ₗ (TensorProduct.mk k (RawChains P ⊗[k] RawChains Q) (RawChains R)).flip w
  suffices h : l = r from LinearMap.congr_fun h xy
  refine TensorProduct.ext' fun u' v' => ?_
  let l₁ := l ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip v'
  let r₁ := r ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip v'
  suffices h : l₁ = r₁ from LinearMap.congr_fun h u'
  refine rawBaseHom_ext P fun a u => ?_
  let l₂ := l ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) ((rawBaseHom P a).f u)
  let r₂ := r ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) ((rawBaseHom P a).f u)
  suffices h : l₂ = r₂ from LinearMap.congr_fun h v'
  refine rawBaseHom_ext Q fun b v => ?_
  let ab := (rawBaseHom P a).f u ⊗ₜ[k] (rawBaseHom Q b).f v
  let l' := A ∘ₗ TensorProduct.mk k (RawChains P ⊗[k] RawChains Q) (RawChains R) ab
  let r' := B ∘ₗ TensorProduct.mk k (RawChains P ⊗[k] RawChains Q) (RawChains R) ab
  suffices h : l' = r' from LinearMap.congr_fun h w
  refine rawBaseHom_ext R fun c t => ?_
  change (pushRawInternal (P.boxtimesAssocHom Q R)).f
      ((rawShuffleInternal (P.boxtimes Q) R).f
        ((rawShuffleInternal P Q).f ab ⊗ₜ[k] (rawBaseHom R c).f t)) =
    (rawShuffleInternal P (Q.boxtimes R)).f ((rawBaseHom P a).f u ⊗ₜ[k]
      (rawShuffleInternal Q R).f ((rawBaseHom Q b).f v ⊗ₜ[k] (rawBaseHom R c).f t))
  dsimp only [ab]
  rw [rawShuffleInternal_base, rawShuffleInternal_base, rawShuffleInternal_base,
    rawShuffleInternal_base, pushRawInternal_base]
  exact congrArg (rawBaseHom (P.boxtimes (Q.boxtimes R)) (a, (b, c))).f
    (ezTotal_assoc (P.left a) (Q.left b) (R.left c) a b c u v t)

/-- The cyclic shuffle is associative under reassociation of the seam and coefficients. -/
theorem shuffle_assoc {E : DGCat k} (P : Bimodule C C) (Q : Bimodule D D) (R : Bimodule E E)
    (x : (complex P).V) (y : (complex Q).V) (z : (complex R).V) :
    (pushHom (P.boxtimesAssocHom Q R)).f
        ((shuffle (P.boxtimes Q) R).f ((shuffle P Q).f (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      (shuffle P (Q.boxtimes R)).f (x ⊗ₜ[k] (shuffle Q R).f (y ⊗ₜ[k] z)) := by
  obtain ⟨u, rfl⟩ := normalize_surjective P x
  obtain ⟨v, rfl⟩ := normalize_surjective Q y
  obtain ⟨w, rfl⟩ := normalize_surjective R z
  change pushNormalized (P.boxtimesAssocHom Q R)
      ((shuffleInternal (P.boxtimes Q) R).f
        ((shuffleInternal P Q).f (normalize P u ⊗ₜ[k] normalize Q v) ⊗ₜ[k] normalize R w)) =
    (shuffleInternal P (Q.boxtimes R)).f (normalize P u ⊗ₜ[k]
      (shuffleInternal Q R).f (normalize Q v ⊗ₜ[k] normalize R w))
  rw [shuffleInternal_normalize, shuffleInternal_normalize, shuffleInternal_normalize,
    shuffleInternal_normalize, pushNormalized_normalize]
  exact congrArg (normalize (P.boxtimes (Q.boxtimes R))) (rawShuffle_assoc P Q R u v w)

end ExoticS4.Strict.Trace

namespace ExoticS4.Strict.Trace

open DGCat TensorProduct GComplex BarShuffle

variable {k : Type} [CommRing k] {C D : DGCat k}
variable (P : Bimodule C C) (Q : Bimodule D D)

/-- Extend a cyclic coefficient on the left by a fixed closed coefficient. -/
def inlCoefficient (a : C.Obj) (x : (P.obj a a).V)
    (hx : x ∈ (P.obj a a).deg 0 0) (hd : (P.obj a a).d x = 0) :
    Bimodule.Hom Q
      (((P.boxtimes Q).restrictSource (inlFunctor C D a)).restrictTarget (inlFunctor C D a)) where
  app b c := (inlBoxtimesLeftHom (P.left a) (Q.left b) a x hx hd).app c
  natural_right b b' c u f :=
    (inlBoxtimesRightHom (P.right a) (Q.right c) a x hx hd).natural b b' f u
  natural_left b c c' f u :=
    (inlBoxtimesLeftHom (P.left a) (Q.left b) a x hx hd).natural c c' f u

/-- Extend a cyclic coefficient on the right by a fixed closed coefficient. -/
def inrCoefficient (b : D.Obj) (y : (Q.obj b b).V)
    (hy : y ∈ (Q.obj b b).deg 0 0) (hd : (Q.obj b b).d y = 0) :
    Bimodule.Hom P
      (((P.boxtimes Q).restrictSource (inrFunctor C D b)).restrictTarget (inrFunctor C D b)) where
  app a c := (inrBoxtimesLeftHom (P.left a) (Q.left b) b y hy hd).app c
  natural_right a a' c u f :=
    (inrBoxtimesRightHom (P.right c) (Q.right b) b y hy hd).natural a a' f u
  natural_left a c c' f u :=
    (inrBoxtimesLeftHom (P.left a) (Q.left b) b y hy hd).natural c c' f u

/-- Shuffling with a length-zero cycle on the left is coordinate pushforward. -/
theorem shuffle_unitLeft (a : C.Obj) (x : (P.obj a a).V)
    (hx : x ∈ (P.obj a a).deg 0 0) (hd : (P.obj a a).d x = 0)
    (y : (complex Q).V) :
    (shuffle P Q).f (insertZero P a x ⊗ₜ[k] y) = (pushHom (inlCoefficient P Q a x hx hd)).f y := by
  obtain ⟨v, rfl⟩ := normalize_surjective Q y
  let u := (rawBaseHom P a).f (barTailIncl (P.left a) a 0 x)
  let φ := inlCoefficient P Q a x hx hd
  have h0 : normalize P u = insertZero P a x := by
    dsimp only [u]
    rw [rawBaseHom_incl, normalize_incl, normalizeLayer_incl, insertZero_eq_sumIncl]
    rfl
  change (shuffleInternal P Q).f (insertZero P a x ⊗ₜ[k] normalize Q v) =
    pushNormalized φ (normalize Q v)
  rw [← h0, shuffleInternal_normalize, pushNormalized_normalize]
  refine congrArg (normalize (P.boxtimes Q)) ?_
  let f := (rawShuffleInternal P Q).f ∘ₗ TensorProduct.mk k (RawChains P) (RawChains Q) u
  let g := (pushRawInternal φ).f
  suffices eq : f = g from LinearMap.congr_fun eq v
  refine rawBaseHom_ext Q fun b v' => ?_
  change (rawShuffleInternal P Q).f (u ⊗ₜ[k] (rawBaseHom Q b).f v') =
    (pushRawInternal φ).f ((rawBaseHom Q b).f v')
  dsimp only [u]
  rw [rawShuffleInternal_base, pushRawInternal_base]
  refine congrArg (rawBaseHom (P.boxtimes Q) (a, b)).f ?_
  let f₁ := ezTotal (P.left a) (Q.left b) a b (barTailIncl (P.left a) a 0 x)
  let g₁ := ((inlFunctor C D a).pushTail (pushLeft φ b) b).f
  suffices h : f₁ = g₁ from LinearMap.congr_fun h v'
  refine GComplex.sum_ext (A := fun n => barT (Q.left b) n b) fun n w => ?_
  change ezTotal (P.left a) (Q.left b) a b (barTailIncl (P.left a) a 0 x)
      (barTailIncl (Q.left b) b n w) = ((inlFunctor C D a).pushTail (pushLeft φ b) b).f
        (barTailIncl (Q.left b) b n w)
  rw [ezTotal_incl, DGFunctor.pushTail_incl]
  exact ezInternal_zero_left (P.left a) (Q.left b) a x hx hd n b w

/-- Shuffling with a length-zero cycle on the right is coordinate pushforward. -/
theorem shuffle_unitRight (b : D.Obj) (y : (Q.obj b b).V)
    (hy : y ∈ (Q.obj b b).deg 0 0) (hd : (Q.obj b b).d y = 0)
    (x : (complex P).V) :
    (shuffle P Q).f (x ⊗ₜ[k] insertZero Q b y) = (pushHom (inrCoefficient P Q b y hy hd)).f x := by
  obtain ⟨u, rfl⟩ := normalize_surjective P x
  let v := (rawBaseHom Q b).f (barTailIncl (Q.left b) b 0 y)
  let φ := inrCoefficient P Q b y hy hd
  have h0 : normalize Q v = insertZero Q b y := by
    dsimp only [v]
    rw [rawBaseHom_incl, normalize_incl, normalizeLayer_incl, insertZero_eq_sumIncl]
    rfl
  change (shuffleInternal P Q).f (normalize P u ⊗ₜ[k] insertZero Q b y) =
    pushNormalized φ (normalize P u)
  rw [← h0, shuffleInternal_normalize, pushNormalized_normalize]
  refine congrArg (normalize (P.boxtimes Q)) ?_
  let f := (rawShuffleInternal P Q).f ∘ₗ (TensorProduct.mk k (RawChains P) (RawChains Q)).flip v
  let g := (pushRawInternal φ).f
  suffices eq : f = g from LinearMap.congr_fun eq u
  refine rawBaseHom_ext P fun a u' => ?_
  change (rawShuffleInternal P Q).f ((rawBaseHom P a).f u' ⊗ₜ[k] v) =
    (pushRawInternal φ).f ((rawBaseHom P a).f u')
  dsimp only [v]
  rw [rawShuffleInternal_base, pushRawInternal_base]
  refine congrArg (rawBaseHom (P.boxtimes Q) (a, b)).f ?_
  let f₁ := (ezTotal (P.left a) (Q.left b) a b).flip (barTailIncl (Q.left b) b 0 y)
  let g₁ := ((inrFunctor C D b).pushTail (pushLeft φ a) a).f
  suffices h : f₁ = g₁ from LinearMap.congr_fun h u'
  refine GComplex.sum_ext (A := fun n => barT (P.left a) n a) fun n w => ?_
  change ezTotal (P.left a) (Q.left b) a b (barTailIncl (P.left a) a n w)
      (barTailIncl (Q.left b) b 0 y) = ((inrFunctor C D b).pushTail (pushLeft φ a) a).f
        (barTailIncl (P.left a) a n w)
  rw [ezTotal_incl, DGFunctor.pushTail_incl]
  exact ezInternal_zero_right (P.left a) (Q.left b) b y hy hd n a w

end ExoticS4.Strict.Trace
