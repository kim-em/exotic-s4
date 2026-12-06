/-
Functoriality of the external bar shuffle.
Route S K.9; F l.254–266, 427–438.
-/
module

public import ExoticS4.Lib.Strict.BarTensorShuffle

/-! # Naturality of the external bar shuffle

Transport along dg functors and module maps commutes with the shuffle of the two-sided bars.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C D C' D' : DGCat k}
variable (F : DGFunctor C C') (G : DGFunctor D D')

/-- Tensor of two left-module maps over the tensor of the seam functors. -/
def LeftModule.Hom.boxtimes {L : C.LeftModule} {K : D.LeftModule}
    {L' : C'.LeftModule} {K' : D'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (ψ : K.Hom (G.restrictLeft K')) :
    (L.boxtimes K).Hom ((F.tensor G).restrictLeft (L'.boxtimes K')) where
  app p := (φ.app p.1).tensorMap (ψ.app p.2)
  natural p q f x := by
    let l := ((φ.app q.1).tensorMap (ψ.app q.2)).f ∘ₗ (boxtimesActHom L K p q).f
    let r := (boxtimesActHom L' K' (F.obj p.1, G.obj p.2) (F.obj q.1, G.obj q.2)).f ∘ₗ
      TensorProduct.map ((F.map p.1 q.1).tensorMap (G.map p.2 q.2)).f
        ((φ.app p.1).tensorMap (ψ.app p.2)).f
    suffices h : l = r from LinearMap.congr_fun h (f ⊗ₜ[k] x)
    refine GComplex.tensor_hom_ext₂ (C.Hom p.1 q.1) (D.Hom p.2 q.2) (L.obj p.1) (K.obj p.2)
      fun hf qf hg qg hx qx hy qy f g x y _ hg_mem hx_mem _ => ?_
    change ((φ.app q.1).tensorMap (ψ.app q.2)).f
        ((boxtimesActHom L K p q).f ((f ⊗ₜ[k] g) ⊗ₜ[k] (x ⊗ₜ[k] y))) =
      (boxtimesActHom L' K' (F.obj p.1, G.obj p.2) (F.obj q.1, G.obj q.2)).f
        ((((F.map p.1 q.1).f f) ⊗ₜ[k] ((G.map p.2 q.2).f g)) ⊗ₜ[k]
          (((φ.app p.1).f x) ⊗ₜ[k] ((ψ.app p.2).f y)))
    rw [boxtimesActHom_tmul L K p q f y hg_mem hx_mem,
      boxtimesActHom_tmul L' K' (F.obj p.1, G.obj p.2) (F.obj q.1, G.obj q.2) _ _
        ((G.map p.2 q.2).deg_le _ _ hg_mem) ((φ.app p.1).deg_le _ _ hx_mem), map_zsmul]
    exact congrArg ((Int.negOnePow (hg * hx) : ℤ) • ·)
      (congrArg₂ (fun u v => u ⊗ₜ[k] v) (φ.natural p.1 q.1 f x) (ψ.natural p.2 q.2 g y))

/-- Tensor of two right-module maps over the tensor of the seam functors. -/
def RightModule.Hom.boxtimes {M : C.RightModule} {N : D.RightModule}
    {M' : C'.RightModule} {N' : D'.RightModule}
    (φ : M.Hom (F.restrictRight M')) (ψ : N.Hom (G.restrictRight N')) :
    (M.boxtimes N).Hom ((F.tensor G).restrictRight (M'.boxtimes N')) where
  app p := (φ.app p.1).tensorMap (ψ.app p.2)
  natural p q f x := by
    let l := ((φ.app p.1).tensorMap (ψ.app p.2)).f ∘ₗ (boxtimesRightActHom M N p q).f
    let r := (boxtimesRightActHom M' N' (F.obj p.1, G.obj p.2) (F.obj q.1, G.obj q.2)).f ∘ₗ
      TensorProduct.map ((φ.app q.1).tensorMap (ψ.app q.2)).f
        ((F.map p.1 q.1).tensorMap (G.map p.2 q.2)).f
    suffices h : l = r from LinearMap.congr_fun h (x ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (M.obj q.1) (N.obj q.2) (C.Hom p.1 q.1) (D.Hom p.2 q.2)
      fun hm qm hn qn hf qf hg qg m n f g _ hn_mem hf_mem _ => ?_
    change ((φ.app p.1).tensorMap (ψ.app p.2)).f
        ((boxtimesRightActHom M N p q).f ((m ⊗ₜ[k] n) ⊗ₜ[k] (f ⊗ₜ[k] g))) =
      (boxtimesRightActHom M' N' (F.obj p.1, G.obj p.2) (F.obj q.1, G.obj q.2)).f
        ((((φ.app q.1).f m) ⊗ₜ[k] ((ψ.app q.2).f n)) ⊗ₜ[k]
          (((F.map p.1 q.1).f f) ⊗ₜ[k] ((G.map p.2 q.2).f g)))
    rw [boxtimesRightActHom_tmul M N p q m g hn_mem hf_mem,
      boxtimesRightActHom_tmul M' N' (F.obj p.1, G.obj p.2) (F.obj q.1, G.obj q.2) _ _
        ((ψ.app q.2).deg_le _ _ hn_mem) ((F.map p.1 q.1).deg_le _ _ hf_mem), map_zsmul]
    exact congrArg ((Int.negOnePow (hn * hf) : ℤ) • ·)
      (congrArg₂ (fun u v => u ⊗ₜ[k] v) (φ.natural p.1 q.1 f m) (ψ.natural p.2 q.2 g n))

/-- Act on an all-length bar tail by a functor of seam categories. -/
def DGFunctor.pushTail {L : C.LeftModule} {L' : C'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (a : C.Obj) :
    GComplex.Hom (barTailInternal L a) (barTailInternal L' (F.obj a)) :=
  GComplex.sumLiftHom fun n => (GComplex.sumInclHom (fun j => barT L' j (F.obj a)) n).comp
    (F.pushBarT φ n a)

theorem DGFunctor.pushTail_incl {L : C.LeftModule} {L' : C'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (a : C.Obj) (n : ℕ) (z : (barT L n a).V) :
    (F.pushTail φ a).f (barTailIncl L a n z) =
      barTailIncl L' (F.obj a) n ((F.pushBarT φ n a).f z) :=
  GComplex.sumLiftHom_incl (A := fun j => barT L j a) _ n z

theorem DGFunctor.pushTail_prepend {L : C.LeftModule} {L' : C'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (a b : C.Obj) (f : (C.Hom a b).V)
    (z : (barTailInternal L a).V) :
    (F.pushTail φ b).f (tailPrepend L b a f z) =
      tailPrepend L' (F.obj b) (F.obj a) ((F.map a b).f f) ((F.pushTail φ a).f z) := by
  suffices h : (F.pushTail φ b).f ∘ₗ tailPrepend L b a f =
      tailPrepend L' (F.obj b) (F.obj a) ((F.map a b).f f) ∘ₗ (F.pushTail φ a).f from
    LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun j => barT L j a) fun j y => ?_
  change (F.pushTail φ b).f (tailPrepend L b a f (barTailIncl L a j y)) =
    tailPrepend L' (F.obj b) (F.obj a) ((F.map a b).f f)
      ((F.pushTail φ a).f (barTailIncl L a j y))
  rw [tailPrepend_incl, F.pushTail_incl, F.pushTail_incl, F.pushBarT_gen, tailPrepend_incl]

/-- The shuffle of bar tails is natural in both seam functors and both left coefficients. -/
theorem pushTail_ezInternal {L : C.LeftModule} {K : D.LeftModule}
    {L' : C'.LeftModule} {K' : D'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (ψ : K.Hom (G.restrictLeft K')) :
    ∀ (n : ℕ) {r s : ℕ}, r + s = n → ∀ (a : C.Obj) (b : D.Obj)
      (u : (barT L r a).V) (v : (barT K s b).V),
      ((F.tensor G).pushTail (φ.boxtimes F G ψ) (a, b)).f
          (ezTotal L K a b (barTailIncl L a r u) (barTailIncl K b s v)) =
        ezTotal L' K' (F.obj a) (G.obj b)
          (barTailIncl L' (F.obj a) r ((F.pushBarT φ r a).f u))
          (barTailIncl K' (G.obj b) s ((G.pushBarT ψ s b).f v))
  | n, r, s, hn, a, b, u, v => by
    let H := (F.tensor G).pushTail (φ.boxtimes F G ψ) (a, b)
    let u₀ := barTailIncl L a r u
    let v₀ := barTailIncl K b s v
    let u₁ := barTailIncl L' (F.obj a) r ((F.pushBarT φ r a).f u)
    let v₁ := barTailIncl K' (G.obj b) s ((G.pushBarT ψ s b).f v)
    have h₀ : H.f (ezZeroPart L K a b u₀ v₀) =
        ezZeroPart L' K' (F.obj a) (G.obj b) u₁ v₁ := by
      dsimp only [u₀, v₀, u₁, v₁]
      rw [ezZeroPart_incl, ezZeroPart_incl]
      cases r <;> cases s
      · exact (F.tensor G).pushTail_incl (φ.boxtimes F G ψ) (a, b) 0 (u ⊗ₜ[k] v)
      all_goals exact map_zero H.f
    have hL : H.f (ezLeftPart L K a b u₀ v₀) =
        ezLeftPart L' K' (F.obj a) (G.obj b) u₁ v₁ := by
      rcases r with _ | r
      · dsimp only [u₀, u₁]
        rw [ezLeftPart_incl_zero, ezLeftPart_incl_zero, map_zero]
      · let f := H.f ∘ₗ (ezLeftPart L K a b).flip v₀ ∘ₗ barTailIncl L a (r + 1)
        let g := (ezLeftPart L' K' (F.obj a) (G.obj b)).flip v₁ ∘ₗ
          barTailIncl L' (F.obj a) (r + 1) ∘ₗ (F.pushBarT φ (r + 1) a).f
        suffices h : f = g from LinearMap.congr_fun h u
        refine barStep_ext (W := barT L r) (c := a) fun a' f' u' => ?_
        change H.f (ezLeftPart L K a b
            (barTailIncl L a (r + 1) (barGen C (barT L r) a a' f' u')) v₀) =
          ezLeftPart L' K' (F.obj a) (G.obj b)
            (barTailIncl L' (F.obj a) (r + 1)
              ((F.pushBarT φ (r + 1) a).f (barGen C (barT L r) a a' f' u'))) v₁
        dsimp only [H]
        rw [F.pushBarT_gen, ← tailPrepend_incl L a a', ← tailPrepend_incl L' (F.obj a) (F.obj a'),
          ezLeftPart_prepend, ezLeftPart_prepend, DGFunctor.pushTail_prepend]
        have hh : ((F.tensor G).map (a', b) (a, b)).f (f' ⊗ₜ[k] D.id b) =
            (F.map a' a).f f' ⊗ₜ[k] D'.id (G.obj b) :=
          congrArg ((F.map a' a).f f' ⊗ₜ[k] ·) (G.map_id b)
        rw [hh]
        exact congrArg (tailPrepend (L'.boxtimes K') (F.obj a, G.obj b) (F.obj a', G.obj b) _)
          (pushTail_ezInternal φ ψ (r + s) rfl a' b u' v)
    have hR : H.f (ezRightPart L K a b u₀ v₀) =
        ezRightPart L' K' (F.obj a) (G.obj b) u₁ v₁ := by
      rcases s with _ | s
      · dsimp only [v₀, v₁]
        rw [ezRightPart_incl_zero, ezRightPart_incl_zero, map_zero]
      · let f := H.f ∘ₗ (ezRightPart L K a b).flip v₀ ∘ₗ barTailIncl L a r
        let g := (ezRightPart L' K' (F.obj a) (G.obj b)).flip v₁ ∘ₗ
          barTailIncl L' (F.obj a) r ∘ₗ (F.pushBarT φ r a).f
        suffices h : f = g from LinearMap.congr_fun h u
        refine (barT L r a).hom_ext fun hu qu w hw => ?_
        let w₀ := barTailIncl L a r w
        let w₁ := barTailIncl L' (F.obj a) r ((F.pushBarT φ r a).f w)
        let f' := H.f ∘ₗ ezRightPart L K a b w₀ ∘ₗ barTailIncl K b (s + 1)
        let g' := ezRightPart L' K' (F.obj a) (G.obj b) w₁ ∘ₗ
          barTailIncl K' (G.obj b) (s + 1) ∘ₗ (G.pushBarT ψ (s + 1) b).f
        suffices h : f' = g' from LinearMap.congr_fun h v
        refine (barT K (s + 1) b).hom_ext fun hv qv z hz => ?_
        refine (barStep_deg_le (W := barT K s) (S := LinearMap.eqLocus f' g')
          fun b' hg qg g' v' hg_mem hv_mem => ?_) hz
        change H.f (ezRightPart L K a b w₀
            (barTailIncl K b (s + 1) (barGen D (barT K s) b b' g' v'))) =
          ezRightPart L' K' (F.obj a) (G.obj b) w₁
            (barTailIncl K' (G.obj b) (s + 1)
              ((G.pushBarT ψ (s + 1) b).f (barGen D (barT K s) b b' g' v')))
        have hw₀ := GComplex.sumIncl_mem (fun i => barT L i a) r hw
        have hw₁ := GComplex.sumIncl_mem (fun i => barT L' i (F.obj a)) r
          ((F.pushBarT φ r a).deg_le _ _ hw)
        have hg' := (G.map b' b).deg_le _ _ hg_mem
        dsimp only [H]
        rw [G.pushBarT_gen, ← tailPrepend_incl K b b', ← tailPrepend_incl K' (G.obj b) (G.obj b'),
          ezRightPart_prepend L K a b b' _ hw₀ hg_mem,
          ezRightPart_prepend L' K' (F.obj a) (G.obj b) (G.obj b') _ hw₁ hg',
          map_zsmul, DGFunctor.pushTail_prepend]
        have hh : ((F.tensor G).map (a, b') (a, b)).f (C.id a ⊗ₜ[k] g') =
            C'.id (F.obj a) ⊗ₜ[k] (G.map b' b).f g' :=
          congrArg (· ⊗ₜ[k] (G.map b' b).f g') (F.map_id a)
        rw [hh]
        exact congrArg ((Int.negOnePow (hu * (hg + 1 - 1)) : ℤ) •
          tailPrepend (L'.boxtimes K') (F.obj a, G.obj b) (F.obj a, G.obj b') _ ·)
            (pushTail_ezInternal φ ψ (r + s) rfl a b' w v')
    change H.f (ezTotal L K a b u₀ v₀) = ezTotal L' K' (F.obj a) (G.obj b) u₁ v₁
    rw [ezTotal_apply_parts, map_add, map_add, h₀, hL, hR, ← ezTotal_apply_parts]
termination_by n _ _ _ _ _ _ _ => n
decreasing_by all_goals omega

/-- Naturality on the direct sums of bar tails. -/
theorem pushTail_ezTotal {L : C.LeftModule} {K : D.LeftModule}
    {L' : C'.LeftModule} {K' : D'.LeftModule}
    (φ : L.Hom (F.restrictLeft L')) (ψ : K.Hom (G.restrictLeft K')) (a : C.Obj) (b : D.Obj)
    (u : (barTailInternal L a).V) (v : (barTailInternal K b).V) :
    ((F.tensor G).pushTail (φ.boxtimes F G ψ) (a, b)).f (ezTotal L K a b u v) =
      ezTotal L' K' (F.obj a) (G.obj b) ((F.pushTail φ a).f u) ((G.pushTail ψ b).f v) := by
  let f := LinearMap.compr₂ (ezTotal L K a b) ((F.tensor G).pushTail (φ.boxtimes F G ψ) (a, b)).f
  let g := ((ezTotal L' K' (F.obj a) (G.obj b)).flip ∘ₗ (G.pushTail ψ b).f).flip ∘ₗ
    (F.pushTail φ a).f
  suffices h : f = g from LinearMap.congr_fun (LinearMap.congr_fun h u) v
  refine GComplex.sum_ext (A := fun n => barT L n a) fun r x =>
    GComplex.sum_ext (A := fun n => barT K n b) fun s y => ?_
  change ((F.tensor G).pushTail (φ.boxtimes F G ψ) (a, b)).f
      (ezTotal L K a b (barTailIncl L a r x) (barTailIncl K b s y)) =
    ezTotal L' K' (F.obj a) (G.obj b) ((F.pushTail φ a).f (barTailIncl L a r x))
      ((G.pushTail ψ b).f (barTailIncl K b s y))
  rw [F.pushTail_incl, G.pushTail_incl]
  exact pushTail_ezInternal F G φ ψ (r + s) rfl a b x y

/-- Bar pushforward applies the right-module map and tail pushforward on each summand. -/
theorem DGFunctor.pushBarTensor_embed {M : C.RightModule} {M' : C'.RightModule}
    {L : C.LeftModule} {L' : C'.LeftModule}
    (φ : M.Hom (F.restrictRight M')) (ψ : L.Hom (F.restrictLeft L')) (a : C.Obj)
    (m : (M.obj a).V) (z : (barTailInternal L a).V) :
    (F.pushBarTensor φ ψ).f (barTailEmbed M L a m z) =
      barTailEmbed M' L' (F.obj a) ((φ.app a).f m) ((F.pushTail ψ a).f z) := by
  suffices h : (F.pushBarTensor φ ψ).f ∘ₗ barTailEmbed M L a m =
      barTailEmbed M' L' (F.obj a) ((φ.app a).f m) ∘ₗ (F.pushTail ψ a).f from
    LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun j => barT L j a) fun j y => ?_
  change (F.pushBarTensor φ ψ).f (barTailEmbed M L a m (barTailIncl L a j y)) =
    barTailEmbed M' L' (F.obj a) ((φ.app a).f m) ((F.pushTail ψ a).f (barTailIncl L a j y))
  rw [barTailEmbed_incl, F.pushTail_incl, barTailEmbed_incl, ← barLayerIncl_eq M L,
    F.pushBarTensor_incl, barLayerIncl_eq, F.pushBarLayer_gen]

/-- Bar maps are determined by homogeneous right coefficients and homogeneous tails. -/
theorem barSum_embed_ext {C : DGCat k} {M : C.RightModule} {L : C.LeftModule}
    {W : Type} [AddCommGroup W] [Module k W] {f g : (barSum M L).V →ₗ[k] W}
    (h : ∀ (c : C.Obj) (m : (M.obj c).V) (z : (barTailInternal L c).V) (hm qm hz qz : ℤ),
      m ∈ (M.obj c).deg hm qm → z ∈ (barTailInternal L c).deg hz qz →
        f (barTailEmbed M L c m z) = g (barTailEmbed M L c m z)) : f = g := by
  refine barSum_ext fun i x => ?_
  refine LinearMap.congr_fun (layerW_ext (M := M) (W := barT L i)
    (f := f ∘ₗ barSumIncl M L i) (g := g ∘ₗ barSumIncl M L i) fun c m z => ?_) x
  let fx := f ∘ₗ barSumIncl M L i ∘ₗ (layerGen M (barT L i) c).flip z
  let gx := g ∘ₗ barSumIncl M L i ∘ₗ (layerGen M (barT L i) c).flip z
  suffices h' : fx = gx from LinearMap.congr_fun h' m
  refine (M.obj c).hom_ext fun hm qm m' hm_mem => ?_
  let fz := f ∘ₗ barSumIncl M L i ∘ₗ layerGen M (barT L i) c m'
  let gz := g ∘ₗ barSumIncl M L i ∘ₗ layerGen M (barT L i) c m'
  suffices h' : fz = gz from LinearMap.congr_fun h' z
  refine (barT L i c).hom_ext fun hz qz z' hz_mem => ?_
  change f (barSumIncl M L i (layerGen M (barT L i) c m' z')) =
    g (barSumIncl M L i (layerGen M (barT L i) c m' z'))
  simpa only [barTailEmbed_incl] using h c m' (barTailIncl L c i z') hm qm hz qz hm_mem
    (GComplex.sumIncl_mem (fun j => barT L j c) i hz_mem)

/-- The two-sided shuffle commutes with simultaneous pushforward of both seam categories
and coefficients (F l.254–266, 427–438). -/
theorem barTensorShuffle_natural {M : C.RightModule} {N : D.RightModule}
    {M' : C'.RightModule} {N' : D'.RightModule} {L : C.LeftModule} {K : D.LeftModule}
    {L' : C'.LeftModule} {K' : D'.LeftModule}
    (φM : M.Hom (F.restrictRight M')) (ψN : N.Hom (G.restrictRight N'))
    (φL : L.Hom (F.restrictLeft L')) (ψK : K.Hom (G.restrictLeft K'))
    (x : (barTensor M L).V) (y : (barTensor N K).V) :
    ((F.tensor G).pushBarTensor (φM.boxtimes F G ψN) (φL.boxtimes F G ψK)).f
        ((barTensorShuffle M N L K).f (x ⊗ₜ[k] y)) =
      (barTensorShuffle M' N' L' K').f
        ((F.pushBarTensor φM φL).f x ⊗ₜ[k] (G.pushBarTensor ψN ψK).f y) := by
  let U := barTensor M L
  let V := barTensor N K
  let P := (F.tensor G).pushBarTensor (φM.boxtimes F G ψN) (φL.boxtimes F G ψK)
  let l := P.f ∘ₗ (barTensorShuffle M N L K).f
  let r := (barTensorShuffle M' N' L' K').f ∘ₗ
    TensorProduct.map (F.pushBarTensor φM φL).f (G.pushBarTensor ψN ψK).f
  suffices h : l = r from LinearMap.congr_fun h (x ⊗ₜ[k] y)
  refine TensorProduct.ext' fun x' y' => ?_
  let f := l ∘ₗ (TensorProduct.mk k U.V V.V).flip y'
  let g := r ∘ₗ (TensorProduct.mk k U.V V.V).flip y'
  suffices h : f = g from LinearMap.congr_fun h x'
  refine barSum_embed_ext (M := M) (L := L) fun a m u hm qm hu qu hm_mem hu_mem => ?_
  let f' := l ∘ₗ TensorProduct.mk k U.V V.V (barTailEmbed M L a m u)
  let g' := r ∘ₗ TensorProduct.mk k U.V V.V (barTailEmbed M L a m u)
  suffices h : f' = g' from LinearMap.congr_fun h y'
  refine barSum_embed_ext (M := N) (L := K) fun b n v hn qn hv qv hn_mem hv_mem => ?_
  change P.f ((barShuffleInternal M N L K).f
      (barTailEmbed M L a m u ⊗ₜ[k] barTailEmbed N K b n v)) =
    (barShuffleInternal M' N' L' K').f
      ((F.pushBarTensor φM φL).f (barTailEmbed M L a m u) ⊗ₜ[k]
        (G.pushBarTensor ψN ψK).f (barTailEmbed N K b n v))
  rw [barShuffleInternal_embed M N L K a b m v hu_mem hn_mem, map_zsmul]
  dsimp only [P]
  rw [DGFunctor.pushBarTensor_embed, pushTail_ezTotal F G,
    F.pushBarTensor_embed, G.pushBarTensor_embed,
    barShuffleInternal_embed M' N' L' K' (F.obj a) (G.obj b) _ _
      ((F.pushTail φL a).deg_le _ _ hu_mem) ((ψN.app b).deg_le _ _ hn_mem)]
  rfl

end ExoticS4.DGCat
