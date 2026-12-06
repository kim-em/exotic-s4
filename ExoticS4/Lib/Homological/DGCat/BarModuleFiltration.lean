/-
Testing exhaustive filtrations of coefficient modules (X l.5837–5839, 6004–6007).
-/
module

public import ExoticS4.Lib.Homological.DGCat.LeftBarCone
public import ExoticS4.Lib.Homological.Filtration
public import ExoticS4.Lib.Homological.DGCat.RightBarCone
public import ExoticS4.Lib.Homological.DGCat.TensorLeftCone
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Testing a filtration of dg modules

A chainwise exhaustive tower of modules gives an exhaustive filtration
after any opposite-sided module test. Finite bar words carry their entire coefficient
support in a finite stage. The same argument applies to a bounding chain,
so the tested filtration is also separated.
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex.Filtration

variable {k : Type} [Field k] {A B : GComplex k}

/-- Compose the comparison to the total complex with a quasi-isomorphism.
The finite stages and their transitions are the same. -/
def postcompose (F : Filtration A) (f : Hom A B) (hf : f.QuasiIso) : Filtration B where
  stage := F.stage
  next := F.next
  incl n := f.comp (F.incl n)
  incl_next n x := congrArg f.f (F.incl_next n x)
  exhaustive := fun ξ => by
    obtain ⟨ζ, rfl⟩ := hf.2 ξ
    obtain ⟨n, η, rfl⟩ := F.exhaustive ζ
    exact ⟨n, η, Hom.mapH_comp _ _ _⟩
  separated n η hη := F.separated n η
    (hf.1 ((Hom.mapH_comp _ _ _).symm.trans (hη.trans (map_zero f.mapH).symm)))

end ExoticS4.GComplex.Filtration

namespace ExoticS4.DGCat

open DirectSum Filter GComplex TensorProduct

variable {k : Type} [Field k] {C : DGCat k}

private theorem directSum_eventually_lifts {ι : Type} {U : ℕ → ι → GComplex k}
    {V : ι → GComplex k} (f : ∀ n i, (U n i).V →ₗ[k] (V i).V)
    (h : ∀ i x, ∀ᶠ n in atTop, x ∈ LinearMap.range (f n i))
    (x : ⨁ i, (V i).V) :
    ∀ᶠ n in atTop, x ∈ LinearMap.range (DirectSum.lmap (f n)) := by
  classical
  refine DirectSum.induction_on x (Eventually.of_forall fun _ => Submodule.zero_mem _) ?_ ?_
  · intro i x
    exact (h i x).mono fun n ⟨y, hy⟩ =>
      ⟨DirectSum.lof k ι (fun i => (U n i).V) i y,
        (DirectSum.lmap_lof (f n) i y).trans (congrArg _ hy)⟩
  · intro x y hx hy
    exact (hx.and hy).mono fun _ hxy => Submodule.add_mem _ hxy.1 hxy.2

private theorem tensor_eventually_lifts {W V : GComplex k} {U : ℕ → GComplex k}
    (f : ∀ n, (U n).V →ₗ[k] V.V)
    (h : ∀ y, ∀ᶠ n in atTop, y ∈ LinearMap.range (f n))
    (x : W.V ⊗[k] V.V) :
    ∀ᶠ n in atTop, x ∈ LinearMap.range
      (TensorProduct.map (LinearMap.id : W.V →ₗ[k] W.V) (f n)) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    exact (h y).mono fun n ⟨z, hz⟩ =>
      ⟨x ⊗ₜ[k] z, (TensorProduct.map_tmul _ _ _ _).trans (congrArg (x ⊗ₜ[k] ·) hz)⟩
  | add _ _ hx hy => exact (hx.and hy).mono fun _ hxy => Submodule.add_mem _ hxy.1 hxy.2

/-- An exhaustive sequence of dg submodules, presented by injective maps to
the total module (X l.5837–5839, 6004–6007). -/
structure LeftModule.Filtration (L : C.LeftModule) where
  /-- The finite stages with the inherited module action. -/
  stage : ℕ → C.LeftModule
  /-- The module maps between successive stages. -/
  next : ∀ n, (stage n).Hom (stage (n + 1))
  /-- The inclusion of each stage into the total module. -/
  incl : ∀ n, (stage n).Hom L
  incl_next : ∀ n a x, ((incl (n + 1)).app a).f (((next n).app a).f x) =
    ((incl n).app a).f x
  incl_injective : ∀ n a, Function.Injective ((incl n).app a).f
  cover : ∀ a (x : (L.obj a).V), ∃ n y, ((incl n).app a).f y = x

namespace LeftModule.Filtration

variable {L : C.LeftModule} (F : L.Filtration)

private theorem eventually_lifts (a : C.Obj) (x : (L.obj a).V) :
    ∀ᶠ n in atTop, x ∈ LinearMap.range ((F.incl n).app a).f := by
  obtain ⟨n, y, hy⟩ := F.cover a x
  have hmono : Monotone (fun i => LinearMap.range ((F.incl i).app a).f) :=
    monotone_nat_of_le_succ fun i _ ⟨w, hw⟩ =>
      ⟨((F.next i).app a).f w, (F.incl_next i a w).trans hw⟩
  exact eventually_atTop.2 ⟨n, fun m hm => hmono hm ⟨y, hy⟩⟩

private theorem tail_eventually_lifts (s : ℕ) (a : C.Obj) (x : (barT L s a).V) :
    ∀ᶠ n in atTop, x ∈ LinearMap.range
      (mapT false (fun b => ((F.incl n).app b).f) s a) := by
  induction s generalizing a with
  | zero => exact F.eventually_lifts a x
  | succ s ih =>
    exact directSum_eventually_lifts
      (U := fun n b => ((C.Hom b a).shift).tensor (barT (F.stage n) s b))
      (V := fun b => ((C.Hom b a).shift).tensor (barT L s b))
      (fun n b => TensorProduct.map LinearMap.id (mapT false (fun c => ((F.incl n).app c).f) s b))
      (fun b => tensor_eventually_lifts _ (ih b)) x

private theorem bar_cover (T : C.RightModule) (x : (barTensor T L).V) :
    ∃ n y, (barMap T (F.incl n)).f y = x :=
  (directSum_eventually_lifts
    (U := fun n => barLayer T (F.stage n)) (V := barLayer T L)
    (fun n s => mapLayer false T (fun a => ((F.incl n).app a).f) s)
    (fun s => directSum_eventually_lifts
      (U := fun n a => (T.obj a).tensor (barT (F.stage n) s a))
      (V := fun a => (T.obj a).tensor (barT L s a))
      (fun n a => TensorProduct.map LinearMap.id (mapT false (fun b => ((F.incl n).app b).f) s a))
      (fun a => tensor_eventually_lifts _ (F.tail_eventually_lifts s a))) x).exists.elim
    fun n hn => ⟨n, hn⟩

private theorem bar_injective (T : C.RightModule) (n : ℕ) :
    Function.Injective (barMap T (F.incl n)).f := by
  let r (a : C.Obj) := (((F.incl n).app a).f).leftInverse
  have hr (a : C.Obj) : r a ∘ₗ ((F.incl n).app a).f = LinearMap.id :=
    LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr (F.incl_injective n a))
  exact (show Function.LeftInverse (barMapV false T r) (barMap T (F.incl n)).f from
    fun x => (barMapV_comp false false T r (fun a => ((F.incl n).app a).f) x).trans
      ((barMapV_congr false T (fun a => DFunLike.congr_fun (hr a)) x).trans
        (barMapV_id T x))).injective

private theorem test_incl_next (T : C.RightModule) (n : ℕ)
    (x : (barTensor T (F.stage n)).V) :
    (barMap T (F.incl (n + 1))).f ((barMap T (F.next n)).f x) =
      (barMap T (F.incl n)).f x :=
  (barMapV_comp false false T _ _ x).trans (barMapV_congr false T
    (fun a => F.incl_next n a) x)

end LeftModule.Filtration

section ChainCover

variable {A : GComplex k} (stage : ℕ → GComplex k)
    (next : ∀ n, GComplex.Hom (stage n) (stage (n + 1))) (incl : ∀ n, GComplex.Hom (stage n) A)
    (compatible : ∀ n x, (incl (n + 1)).f ((next n).f x) = (incl n).f x)

private def chainTrans (n : ℕ) : ∀ m, GComplex.Hom (stage n) (stage (n + m))
  | 0 => Hom.id _
  | m + 1 => (next (n + m)).comp (chainTrans n m)

include compatible in
private theorem chainTrans_incl (n : ℕ) (x : (stage n).V) :
    ∀ m, (incl (n + m)).f ((chainTrans stage next n m).f x) = (incl n).f x
  | 0 => rfl
  | m + 1 => (compatible (n + m) _).trans (chainTrans_incl n x m)

private theorem chainTrans_mapH (n : ℕ) (ξ : (stage n).H) :
    ∀ m, (chainTrans stage next n m).mapH ξ = transH stage next n m ξ
  | 0 => Hom.mapH_id _ _
  | m + 1 => (Hom.mapH_comp _ _ _).trans (congrArg _ (chainTrans_mapH n ξ m))

/-- Injective compatible chain maps that cover every chain give a filtration.
In particular, a cycle and any primitive for it both occur at a finite stage. -/
def _root_.ExoticS4.GComplex.Filtration.ofChainCover (inj : ∀ n, Function.Injective (incl n).f)
    (cover : ∀ x : A.V, ∃ n y, (incl n).f y = x) : GComplex.Filtration A where
  stage := stage
  next := next
  incl := incl
  incl_next := compatible
  exhaustive := fun ξ => by
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    obtain ⟨n, y, hy⟩ := cover x
    have hy' : (stage n).d y = 0 := inj n
      (((incl n).comm_apply y).trans (by rw [hy, hx, map_zero]))
    exact ⟨n, (stage n).cls y hy', (Hom.mapH_cls _ _ _).trans (cls_congr _ _ _ hy)⟩
  separated := fun n η hη => by
    obtain ⟨y, _, rfl⟩ := exists_cls η
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hη
    obtain ⟨z, hz⟩ := hη
    obtain ⟨m, w, hw⟩ := cover z
    obtain ⟨w', hw'⟩ : ∃ w' : (stage (n + m)).V, (incl (n + m)).f w' = z :=
      by
        rw [Nat.add_comm n m]
        exact ⟨(chainTrans stage next m n).f w,
          (chainTrans_incl stage next incl compatible m w n).trans hw⟩
    have hd : (stage (n + m)).d w' = (chainTrans stage next n m).f y :=
      inj (n + m) (by rw [(incl (n + m)).comm_apply, hw', hz, chainTrans_incl _ _ _ compatible])
    refine ⟨m, (chainTrans_mapH stage next n _ m).symm.trans ?_⟩
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists]
    exact ⟨w', hd⟩

end ChainCover

namespace LeftModule.Filtration

variable {L : C.LeftModule} (F : L.Filtration)

/-- Derived tensor by a right test carries the specified increasing tower
to an exhaustive and separated filtration (X l.6004–6007). -/
def test (T : C.RightModule) : GComplex.Filtration (barTensor T L) :=
  GComplex.Filtration.ofChainCover (fun n => barTensor T (F.stage n))
    (fun n => barMap T (F.next n)) (fun n => barMap T (F.incl n))
    (by exact F.test_incl_next T) (by exact F.bar_injective T) (by exact F.bar_cover T)

/-- The length-zero layer is the initial module. The later layers are the
module cones of the transition maps, before testing (X l.6004–6007). -/
def layer : ℕ → C.LeftModule
  | 0 => F.stage 0
  | n + 1 => LeftModule.cone (F.next n)

/-- In each positive layer the canonical tested comparison preserves the
cofiber, including its suspension (X l.6004–6007). -/
theorem test_layer (T : C.RightModule) (n : ℕ) :
    QuasiIsomorphic (barTensor T (F.layer (n + 1))) (GComplex.cone ((F.test T).next n)) :=
  ⟨_, leftBarCone T (F.next n), Hom.id _, leftBarCone_quasiIso T (F.next n),
    (Hom.id _).quasiIso_of_bijective Function.bijective_id⟩

/-- A double filtration of modules gives the double filtration of every right
test used by the graph comparison (X l.5155–5174, 5525–5539). -/
theorem test_doubleFiltered (I : ∀ p, (F.layer p).Filtration) (T : C.RightModule) :
    DoubleFiltered (barTensor T L) (fun p n => barTensor T ((I p).layer n)) := by
  have h (p : ℕ) : Filtered (barTensor T (F.layer p))
      (fun n => barTensor T ((I p).layer n)) :=
    ⟨(I p).test T, ⟨_, Hom.id _, Hom.id _,
      (Hom.id _).quasiIso_of_bijective Function.bijective_id,
      (Hom.id _).quasiIso_of_bijective Function.bijective_id⟩, (I p).test_layer T⟩
  refine ⟨F.test T, h 0, fun p => ?_⟩
  obtain ⟨S, h₀, hs⟩ := h (p + 1)
  let f := leftBarCone T (F.next p)
  have hf := leftBarCone_bijective T (F.next p)
  let g := f.inverse hf
  exact ⟨S.postcompose g (g.quasiIso_of_bijective (LinearEquiv.ofBijective f.f hf).symm.bijective),
    h₀, hs⟩

end LeftModule.Filtration

/-- The reflected exhaustive sequence of dg submodules
(X l.5172–5173, 5837–5839). -/
structure RightModule.Filtration (M : C.RightModule) where
  /-- The finite stages with the inherited module action. -/
  stage : ℕ → C.RightModule
  /-- The module maps between successive stages. -/
  next : ∀ n, (stage n).Hom (stage (n + 1))
  /-- The inclusion of each stage into the total module. -/
  incl : ∀ n, (stage n).Hom M
  incl_next : ∀ n a x, ((incl (n + 1)).app a).f (((next n).app a).f x) =
    ((incl n).app a).f x
  incl_injective : ∀ n a, Function.Injective ((incl n).app a).f
  cover : ∀ a (x : (M.obj a).V), ∃ n y, ((incl n).app a).f y = x

namespace RightModule.Filtration

variable {M : C.RightModule} (F : M.Filtration)

private theorem tensor_eventually_lifts_left {V W : GComplex k} {U : ℕ → GComplex k}
    (f : ∀ n, (U n).V →ₗ[k] V.V)
    (h : ∀ x, ∀ᶠ n in atTop, x ∈ LinearMap.range (f n))
    (x : V.V ⊗[k] W.V) :
    ∀ᶠ n in atTop, x ∈ LinearMap.range
      (TensorProduct.map (f n) (LinearMap.id : W.V →ₗ[k] W.V)) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    exact (h x).mono fun n ⟨z, hz⟩ =>
      ⟨z ⊗ₜ[k] y, (TensorProduct.map_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[k] y) hz)⟩
  | add _ _ hx hy => exact (hx.and hy).mono fun _ hxy => Submodule.add_mem _ hxy.1 hxy.2

private theorem eventually_lifts (a : C.Obj) (x : (M.obj a).V) :
    ∀ᶠ n in atTop, x ∈ LinearMap.range ((F.incl n).app a).f := by
  obtain ⟨n, y, hy⟩ := F.cover a x
  have hmono : Monotone (fun i => LinearMap.range ((F.incl i).app a).f) :=
    monotone_nat_of_le_succ fun i _ ⟨w, hw⟩ =>
      ⟨((F.next i).app a).f w, (F.incl_next i a w).trans hw⟩
  exact eventually_atTop.2 ⟨n, fun m hm => hmono hm ⟨y, hy⟩⟩

private theorem bar_cover (T : C.LeftModule) (x : (barTensor M T).V) :
    ∃ n y, (barMapRight (F.incl n) T).f y = x := by
  obtain ⟨n, hn⟩ := (directSum_eventually_lifts
    (U := fun n => barLayer (F.stage n) T) (V := barLayer M T)
    (fun n s => mapFirstLayerW (fun a => ((F.incl n).app a).f) (barT T s))
    (fun s => directSum_eventually_lifts
      (U := fun n a => ((F.stage n).obj a).tensor (barT T s a))
      (V := fun a => (M.obj a).tensor (barT T s a))
      (fun n a => TensorProduct.map ((F.incl n).app a).f LinearMap.id)
      (fun a => tensor_eventually_lifts_left _ (F.eventually_lifts a))) x).exists
  exact ⟨n, (Strict.Bimodule.barMapRight_first (F.incl n) T).symm ▸ hn⟩

private theorem bar_injective (T : C.LeftModule) (n : ℕ) :
    Function.Injective (barMapRight (F.incl n) T).f := by
  rw [Strict.Bimodule.barMapRight_first]
  let r (a : C.Obj) := (((F.incl n).app a).f).leftInverse
  have hr a : r a ∘ₗ ((F.incl n).app a).f = LinearMap.id :=
    LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr (F.incl_injective n a))
  exact (show Function.LeftInverse (barMapFirst r T) _ from fun x =>
    (LinearMap.congr_fun (barMapFirst_comp r (fun a => ((F.incl n).app a).f) T) x).trans
      (by rw [show (fun a => r a ∘ₗ ((F.incl n).app a).f) = _ from funext hr,
        barMapFirst_id, LinearMap.id_apply])).injective

/-- The reflected module tower gives the tested filtration on the other side
(X l.5172–5173, 5837–5839). -/
def test (T : C.LeftModule) : GComplex.Filtration (barTensor M T) :=
  GComplex.Filtration.ofChainCover (fun n => barTensor (F.stage n) T)
    (fun n => barMapRight (F.next n) T) (fun n => barMapRight (F.incl n) T)
    (fun n => barMapRight_comp _ _ _ (fun a x => (F.incl_next n a x).symm) T)
    (by exact F.bar_injective T) (by exact F.bar_cover T)

/-- The first stage and successive module cofibers of the reflected tower
(X l.5172–5173, 5837–5839). -/
def layer : ℕ → C.RightModule
  | 0 => F.stage 0
  | n + 1 => RightModule.cone (F.next n)

set_option maxHeartbeats 500000 in
-- The proof unfolds the tested cone and the filtered transition.
/-- Testing commutes with the positive cofibers of the reflected tower
(X l.5172–5173, 5837–5839). -/
theorem test_layer (T : C.LeftModule) (n : ℕ) :
    QuasiIsomorphic (barTensor (F.layer (n + 1)) T) (GComplex.cone ((F.test T).next n)) :=
  ⟨_, Hom.id _, rightBarCone (F.next n) T,
    (Hom.id _).quasiIso_of_bijective Function.bijective_id,
    (rightBarCone (F.next n) T).quasiIso_of_bijective (rightBarCone_bijective (F.next n) T)⟩

/-- The double filtration of the reflected graph comparison, with the right
module action retained before testing (X l.5172–5173, 5525–5539). -/
theorem test_doubleFiltered (I : ∀ p, (F.layer p).Filtration) (T : C.LeftModule) :
    DoubleFiltered (barTensor M T) (fun p n => barTensor ((I p).layer n) T) := by
  have h (p : ℕ) : Filtered (barTensor (F.layer p) T)
      (fun n => barTensor ((I p).layer n) T) :=
    ⟨(I p).test T, ⟨_, Hom.id _, Hom.id _,
      (Hom.id _).quasiIso_of_bijective Function.bijective_id,
      (Hom.id _).quasiIso_of_bijective Function.bijective_id⟩, (I p).test_layer T⟩
  refine ⟨F.test T, h 0, fun p => ?_⟩
  obtain ⟨S, h₀, hs⟩ := h (p + 1)
  let f := rightBarCone (F.next p) T
  exact ⟨S.postcompose f (f.quasiIso_of_bijective (rightBarCone_bijective _ _)), h₀, hs⟩

end RightModule.Filtration
end ExoticS4.DGCat
