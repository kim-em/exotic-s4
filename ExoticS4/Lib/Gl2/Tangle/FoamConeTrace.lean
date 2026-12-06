/- Cone additivity in the finite foam dg model, F lines 2587–2601. -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCone
public import ExoticS4.Lib.Gl2.Tangle.QuantumFibre
public import ExoticS4.Lib.Strict.TraceConeIdentity

/-!
# The cyclic class of a finite foam cone

Adjoin the actual shift and cone of a chain map to a small family of foam
complexes. The two sides of the cone are kept as graded matrices in the
full quantum-graded dg category. The cone primitive then gives additivity
in the normalized cyclic complex, before applying any exterior insertion.
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory TensorProduct DGCat
open ExoticS4.Strict

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [CommRing k]
  [Algebra k R] {P : Pigments R} {B : Type}

private def matrixIncl (K L : Cx (FoamCat P k B)) :
    (K.X ⟶ L.X) →ₗ[k] (homComplex K L).V :=
  homIncl K L 0 ∘ₗ
    { toFun := matrixAtZero K L
      map_add' := fun _ _ => funext fun _ => funext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => funext fun _ => funext fun _ => Subtype.ext rfl }

private theorem matrixIncl_homog (K L : Cx (FoamCat P k B))
    (h : ℤ) (f : K.X ⟶ L.X) (hf : IsHomog K.deg L.deg h f) :
    matrixIncl K L f ∈ (homComplex K L).deg h 0 := by
  apply homIncl_homog
  intro i j hz
  exact hf i j (fun he => hz (by
    apply Subtype.ext
    exact congrArg (fun m : K.X.X i ⟶ L.X.X j => m.val) he))

private theorem matrixIncl_d (K L : Cx (FoamCat P k B)) (f : K.X ⟶ L.X) :
    (homComplex K L).d (matrixIncl K L f) =
      matrixIncl K L (Cx.homDifferential (k := k) K L f) := by
  change (homComplex K L).d (homIncl K L 0 (matrixAtZero K L f)) =
    homIncl K L 0 (matrixAtZero K L (Cx.homDifferential (k := k) K L f))
  rw [hom_d_incl]
  apply congrArg (homIncl K L 0)
  apply matrixForget_injective K L 0
  rw [matrixForget_d, matrixForget_atZero, matrixForget_atZero, Cx.matrixMap_differential]
  rfl

private theorem matrixIncl_comp (K L M : Cx (FoamCat P k B)) (f : K.X ⟶ L.X) (g : L.X ⟶ M.X) :
    homCompL K L M (matrixIncl L M g) (matrixIncl K L f) = matrixIncl K M (f ≫ g) := by
  change homCompL K L M (homIncl L M 0 (matrixAtZero L M g))
    (homIncl K L 0 (matrixAtZero K L f)) = homIncl K M 0 (matrixAtZero K M (f ≫ g))
  rw [homCompL_incl]
  apply homIncl_congr K M (zero_add 0)
  rw [matrixForget_compQ, matrixForget_atZero, matrixForget_atZero, matrixForget_atZero]
  exact (forgetDegree.mapMat_.map_comp f g).symm

/-- The two new objects in the finite cone extension. -/
inductive ConeExtension
  | shiftedSource
  | cone

variable {I : Type} (F : I → Cx (FoamCat P k B)) {a b : I}

/-- Adjoin the actual shift and cone to a small family of finite complexes.
The old family keeps its original objects and its full dg Hom complexes. -/
@[expose] def coneFamily (f : F a ⟶ F b) : I ⊕ ConeExtension → Cx (FoamCat P k B)
  | .inl i => F i
  | .inr .shiftedSource => (F a).hShift 1
  | .inr .cone => Cx.cone f

variable (f : F a ⟶ F b)

local notation "D" => dgCatOn (coneFamily F f)
local notation "s" => (Sum.inr ConeExtension.shiftedSource : I ⊕ ConeExtension)
local notation "t" => (Sum.inl b : I ⊕ ConeExtension)
local notation "c" => (Sum.inr ConeExtension.cone : I ⊕ ConeExtension)
local notation "x" => (Sum.inl a : I ⊕ ConeExtension)

private theorem coneFamily_comp (i j l : I ⊕ ConeExtension)
    (u : (coneFamily F f i).X ⟶ (coneFamily F f j).X)
    (v : (coneFamily F f j).X ⟶ (coneFamily F f l).X) :
    (D).compL i j l (matrixIncl _ _ v) (matrixIncl _ _ u) = matrixIncl _ _ (u ≫ v) :=
  (TensorProduct.lift.tmul _ _).trans (matrixIncl_comp _ _ _ u v)

private theorem coneFamily_diff (i j : I ⊕ ConeExtension)
    (u : (coneFamily F f i).X ⟶ (coneFamily F f j).X) :
    ((D).Hom i j).d (matrixIncl _ _ u) =
      matrixIncl _ _ (Cx.homDifferential (k := k) (coneFamily F f i) (coneFamily F f j) u) :=
  matrixIncl_d _ _ u

/-- The actual block maps for the normalized cyclic cone identity.
The off-diagonal entry is the given foam chain map read from the shifted source. -/
def coneBlocks : Trace.ConeBlocks (C := D) s t c where
  inclX := matrixIncl _ _ (Cx.coneInclSource f)
  inclY := matrixIncl _ _ (Cx.coneInclTarget f)
  projX := matrixIncl _ _ (Cx.coneProjSource f)
  projY := matrixIncl _ _ (Cx.coneProjTarget f)
  arrow := matrixIncl _ _ f.f
  inclX_deg := matrixIncl_homog _ _ _ _ (Cx.coneInclSource_deg f)
  inclY_deg := matrixIncl_homog _ _ _ _ (Cx.coneInclTarget_deg f)
  projX_deg := matrixIncl_homog _ _ _ _ (Cx.coneProjSource_deg f)
  projY_deg := matrixIncl_homog _ _ _ _ (Cx.coneProjTarget_deg f)
  arrow_deg := matrixIncl_homog _ _ _ _ (Cx.coneArrow_deg f)
  d_inclX := by
    rw [coneFamily_diff F f s c, coneFamily_comp F f s t c]
    exact congrArg (matrixIncl _ _) (Cx.coneInclSource_d f)
  d_inclY := by
    rw [coneFamily_diff F f t c]
    exact (congrArg (matrixIncl _ _) (Cx.coneInclTarget_d f)).trans (map_zero _)
  d_projX := by
    rw [coneFamily_diff F f c s]
    exact (congrArg (matrixIncl _ _) (Cx.coneProjSource_d f)).trans (map_zero _)
  d_projY := by
    rw [coneFamily_diff F f c t, coneFamily_comp F f c s t]
    let m := matrixIncl (Cx.cone f) (F b)
    exact (congrArg m (Cx.coneProjTarget_d f)).trans (map_neg m _)
  d_arrow := by
    rw [coneFamily_diff F f s t]
    exact (congrArg (matrixIncl _ _) (Cx.coneArrow_d f)).trans (map_zero _)
  projX_inclX := by
    rw [coneFamily_comp F f s c s]
    exact congrArg (matrixIncl _ _) (Cx.coneInclSource_projSource f)
  projY_inclY := by
    rw [coneFamily_comp F f t c t]
    exact congrArg (matrixIncl _ _) (Cx.coneInclTarget_projTarget f)
  projX_inclY := by
    rw [coneFamily_comp F f t c s]
    exact (congrArg (matrixIncl _ _) (Cx.coneInclTarget_projSource f)).trans (map_zero _)
  split := by
    rw [coneFamily_comp F f c s c, coneFamily_comp F f c t c]
    let m := matrixIncl (Cx.cone f) (Cx.cone f)
    exact (map_add m _ _).symm.trans (congrArg m (Cx.cone_split f))

private theorem functor_compL {C E : DGCat k} (G : DGFunctor C E) (i j l : C.Obj)
    (u : (C.Hom i j).V) (v : (C.Hom j l).V) :
    (G.map i l).f (C.compL i j l v u) =
      E.compL (G.obj i) (G.obj j) (G.obj l) ((G.map j l).f v) ((G.map i j).f u) :=
  G.map_comp i j l u v

private def mapConeBlocks {C E : DGCat k} (G : DGFunctor C E) {S T K : C.Obj}
    (M : Trace.ConeBlocks S T K) : Trace.ConeBlocks (G.obj S) (G.obj T) (G.obj K) where
  inclX := (G.map S K).f M.inclX
  inclY := (G.map T K).f M.inclY
  projX := (G.map K S).f M.projX
  projY := (G.map K T).f M.projY
  arrow := (G.map S T).f M.arrow
  inclX_deg := (G.map S K).map_mem_deg M.inclX_deg
  inclY_deg := (G.map T K).map_mem_deg M.inclY_deg
  projX_deg := (G.map K S).map_mem_deg M.projX_deg
  projY_deg := (G.map K T).map_mem_deg M.projY_deg
  arrow_deg := (G.map S T).map_mem_deg M.arrow_deg
  d_inclX := ((G.map S K).comm_apply _).symm.trans
    ((congrArg (G.map S K).f M.d_inclX).trans (functor_compL G S T K M.arrow M.inclY))
  d_inclY := ((G.map T K).comm_apply _).symm.trans
    ((congrArg (G.map T K).f M.d_inclY).trans (map_zero _))
  d_projX := ((G.map K S).comm_apply _).symm.trans
    ((congrArg (G.map K S).f M.d_projX).trans (map_zero _))
  d_projY := ((G.map K T).comm_apply _).symm.trans
    ((congrArg (G.map K T).f M.d_projY).trans
      ((map_neg (G.map K T).f _).trans (congrArg Neg.neg (functor_compL G K S T M.projX M.arrow))))
  d_arrow := ((G.map S T).comm_apply _).symm.trans
    ((congrArg (G.map S T).f M.d_arrow).trans (map_zero _))
  projX_inclX := (functor_compL G S K S M.inclX M.projX).symm.trans
    ((congrArg (G.map S S).f M.projX_inclX).trans (G.map_id S))
  projY_inclY := (functor_compL G T K T M.inclY M.projY).symm.trans
    ((congrArg (G.map T T).f M.projY_inclY).trans (G.map_id T))
  projX_inclY := (functor_compL G T K S M.inclY M.projX).symm.trans
    ((congrArg (G.map T S).f M.projX_inclY).trans (map_zero _))
  split := by
    rw [← functor_compL G K S K, ← functor_compL G K T K, ← map_add, M.split, G.map_id]

/-- A dg functor carries the concrete cone identity to its normalized cyclic
complex, using the images of the four blocks and the two shift maps
(F l.2599–2601). -/
theorem identityClass_map_cone {E : DGCat k} (G : DGFunctor D E) :
    Trace.identityClass (G.obj c) = Trace.identityClass (G.obj t) -
      Trace.identityClass (G.obj x) := by
  let u : ((D).Hom x s).V := matrixIncl _ _ (𝟙 (F a).X)
  let v : ((D).Hom s x).V := matrixIncl _ _ (𝟙 (F a).X)
  have hu : ((D).Hom x s).d u = 0 :=
    (coneFamily_diff F f x s _).trans
      ((congrArg (matrixIncl _ _) (Cx.hShift_to_d (k := k) (F a) 1)).trans (map_zero _))
  have hv : ((D).Hom s x).d v = 0 :=
    (coneFamily_diff F f s x _).trans
      ((congrArg (matrixIncl _ _) (Cx.hShift_from_d (k := k) (F a) 1)).trans (map_zero _))
  have huv : (D).compL s x s u v = (D).id s :=
    (coneFamily_comp F f s x s _ _).trans (congrArg (matrixIncl _ _) (Category.id_comp _))
  have hvu : (D).compL x s x v u = (D).id x :=
    (coneFamily_comp F f x s x _ _).trans (congrArg (matrixIncl _ _) (Category.id_comp _))
  exact (mapConeBlocks G (coneBlocks F f)).identityClass_triangle
    (f := (G.map x s).f u) (g := (G.map s x).f v)
    ((G.map x s).map_mem_deg (matrixIncl_homog _ _ _ _ (Cx.hShift_to_deg (F a) 1)))
    ((G.map s x).map_mem_deg (matrixIncl_homog _ _ _ _ (Cx.hShift_from_deg (F a) 1)))
    ((G.map x s).map_closed hu) ((G.map s x).map_closed hv)
    ((functor_compL G s x s v u).symm.trans ((congrArg (G.map s s).f huv).trans (G.map_id s)))
    ((functor_compL G x s x u v).symm.trans ((congrArg (G.map x x).f hvu).trans (G.map_id x)))

/-- The normalized cyclic identity of a finite foam cone is target minus source.
The two shift maps are identity matrices of degrees `-1` and `+1`
(F l.2595–2601). -/
theorem identityClass_cone :
    Trace.identityClass (C := D) c = Trace.identityClass t - Trace.identityClass x :=
  identityClass_map_cone F f (DGFunctor.id D)

/-- A chain map into the complex of an exterior carries the concrete foam
cone identity to that complex (F l.2587–2601). -/
theorem mapH_identityClass_cone {Z : GComplex k}
    (insert : GComplex.Hom (Trace.complex (Bimodule.diagonal D)) Z) :
    insert.mapH (Trace.identityClass (C := D) c) =
      insert.mapH (Trace.identityClass t) - insert.mapH (Trace.identityClass x) := by
  rw [identityClass_cone F f, map_sub]

private def reduceFamily (W : I → Cx (FoamCat P k B)) :
    DGFunctor (dgCatOn W) (Reduced.dgCatOn W) where
  obj i := i
  map i j := Reduced.reduceHom (W i) (W j)
  map_id _ := rfl
  map_comp i j l u v := by
    change (Reduced.reduceHom (W i) (W l)).f
      (TensorProduct.lift (homCompL (W i) (W j) (W l)) (v ⊗ₜ u)) =
      TensorProduct.lift (Reduced.homCompL (W i) (W j) (W l))
        ((Reduced.reduceHom (W j) (W l)).f v ⊗ₜ (Reduced.reduceHom (W i) (W j)).f u)
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact Reduced.homCompL_reduce (W i) (W j) (W l) v u

/-- Cone additivity also holds in the actual degree-aware reduced foam dg
category, with the same finite object family (F l.2599–2601). -/
theorem reducedIdentityClass_cone :
    Trace.identityClass (C := Reduced.dgCatOn (coneFamily F f)) c =
      Trace.identityClass t - Trace.identityClass x :=
  identityClass_map_cone F f (reduceFamily (coneFamily F f))

end ExoticS4.Gl2.Tangle.FoamCat
