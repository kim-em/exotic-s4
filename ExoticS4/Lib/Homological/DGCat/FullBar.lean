module

public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit
public import ExoticS4.Lib.Homological.Subcomplex

/-!
# Restricting a sewing to a full subcategory

The width stages of X l.2025–2038, 2221–2228 keep every morphism complex between
the retained arguments. The cap modules restrict along the same inclusion.
-/

@[expose] public section

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k]

/-- Keep exactly the objects satisfying `P` and the entire Hom complexes
between those objects (X l.2027–2028). -/
def fullSubcategory (C : DGCat k) (P : C.Obj → Prop) : DGCat k where
  Obj := Subtype P
  Hom a b := C.Hom a.val b.val
  comp a b c := C.comp a.val b.val c.val
  id a := C.id a.val
  id_deg a := C.id_deg a.val
  id_closed a := C.id_closed a.val
  id_comp a b := C.id_comp a.val b.val
  comp_id a b := C.comp_id a.val b.val
  assoc a b c d := C.assoc a.val b.val c.val d.val

/-- The dg functor including the retained objects with their original morphisms. -/
def fullInclusion (C : DGCat k) (P : C.Obj → Prop) : DGFunctor (C.fullSubcategory P) C where
  obj := Subtype.val
  map a b := GComplex.Hom.id (C.Hom a.val b.val)
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

variable {C : DGCat k} (P : C.Obj → Prop) (M : C.RightModule) (L : C.LeftModule)

/-- Sewing the restrictions of the same caps over the full subcategory (X l.2025–2028). -/
noncomputable def fullBar : GComplex k :=
  barTensor ((C.fullInclusion P).restrictRight M) ((C.fullInclusion P).restrictLeft L)

/-- Include the strings of the restricted sewing in the original bar (X l.2032–2038). -/
noncomputable def fullBarInclusion : GComplex.Hom (fullBar P M L) (barTensor M L) :=
  (C.fullInclusion P).restrictedBarComparison M L

/-- Any retained argument carries its original cap pairing across the inclusion
(X l.2036, 2251–2252). -/
theorem fullBarInclusion_pair (a : (C.fullSubcategory P).Obj) (m : (M.obj a.val).V)
    (x : (L.obj a.val).V) :
    (fullBarInclusion P M L).f
      ((barPair ((C.fullInclusion P).restrictRight M) ((C.fullInclusion P).restrictLeft L) a).f
        (m ⊗ₜ x)) = (barPair M L a.val).f (m ⊗ₜ x) :=
  (C.fullInclusion P).restrictedBarComparison_pair M L a m x

section Nested

variable {P} {Q : C.Obj → Prop}

/-- Include one full subcategory into a larger full subcategory
(X l.2223–2225). -/
def fullSubcategoryMap (h : ∀ c, P c → Q c) :
    DGFunctor (C.fullSubcategory P) (C.fullSubcategory Q) where
  obj c := ⟨c.val, h c.val c.property⟩
  map a b := GComplex.Hom.id (C.Hom a.val b.val)
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- A containment of full subcategories gives the corresponding map of
restricted bars, with both caps unchanged on the common arguments (X l.2223–2225). -/
noncomputable def fullBarMap (h : ∀ c, P c → Q c) :
    GComplex.Hom (fullBar P M L) (fullBar Q M L) :=
  let G := C.fullInclusion Q
  (fullSubcategoryMap h).pushBarTensor
    (M₁ := (C.fullInclusion P).restrictRight M) (M₂ := G.restrictRight M)
    (L₁ := (C.fullInclusion P).restrictLeft L) (L₂ := G.restrictLeft L)
    { app c := GComplex.Hom.id (M.obj c.val), natural _ _ _ _ := rfl }
    { app c := GComplex.Hom.id (L.obj c.val), natural _ _ _ _ := rfl }

/-- The maps between full bar stages commute with inclusion in the total bar
(X l.2223–2225, 2244–2245). -/
theorem fullBarInclusion_map (h : ∀ c, P c → Q c) (x : (fullBar P M L).V) :
    (fullBarInclusion Q M L).f ((fullBarMap M L h).f x) = (fullBarInclusion P M L).f x := by
  let F := fullSubcategoryMap h
  let G := C.fullInclusion Q
  let μ : ((C.fullInclusion P).restrictRight M).Hom (F.restrictRight (G.restrictRight M)) :=
    { app c := GComplex.Hom.id (M.obj c.val), natural _ _ _ _ := rfl }
  let ν : (G.restrictRight M).Hom (G.restrictRight M) :=
    { app c := GComplex.Hom.id (M.obj c.val), natural _ _ _ _ := rfl }
  let leftSource : ((C.fullInclusion P).restrictLeft L).Hom (F.restrictLeft (G.restrictLeft L)) :=
    { app c := GComplex.Hom.id (L.obj c.val), natural _ _ _ _ := rfl }
  let leftTarget : (G.restrictLeft L).Hom (G.restrictLeft L) :=
    { app c := GComplex.Hom.id (L.obj c.val), natural _ _ _ _ := rfl }
  exact F.pushBarTensor_comp G μ ν leftSource leftTarget x

end Nested

section Width

variable (w : C.Obj → ℕ)

private def eventuallyIn {V : Type} [AddCommGroup V] [Module k V]
    (S : ℕ → Submodule k V) : Submodule k V where
  carrier := {x | ∃ n, ∀ m ≥ n, x ∈ S m}
  zero_mem' := ⟨0, fun _ _ => zero_mem _⟩
  add_mem' := by
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨max p q, fun m hm => add_mem (hp m ((le_max_left p q).trans hm))
      (hq m ((le_max_right p q).trans hm))⟩
  smul_mem' := fun a _ ⟨n, hn⟩ => ⟨n, fun m hm => Submodule.smul_mem _ a (hn m hm)⟩

local notation "I" n => C.fullInclusion (fun c => w c ≤ n)

private def restrictedLeftId (n : ℕ) :
    ((I n).restrictLeft L).Hom ((I n).restrictLeft L) where
  app c := GComplex.Hom.id ((L.obj c.val))
  natural _ _ _ _ := rfl

private def restrictedRightId (n : ℕ) :
    ((I n).restrictRight M).Hom ((I n).restrictRight M) where
  app c := GComplex.Hom.id ((M.obj c.val))
  natural _ _ _ _ := rfl

open Classical in
private noncomputable def tailRange (s : ℕ) (c : C.Obj) (n : ℕ) :
    Submodule k (barT L s c).V :=
  if hc : w c ≤ n then
    LinearMap.range ((I n).pushBarT (restrictedLeftId L w n) s ⟨c, hc⟩).f
  else ⊥

private theorem tail_eventuallyIn (s : ℕ) (c : C.Obj) (x : (barT L s c).V) :
    x ∈ eventuallyIn (tailRange L w s c) := by
  induction s generalizing c with
  | zero =>
    exact ⟨w c, fun n hn => by
      rw [tailRange, dite_eq_left hn]
      exact ⟨x, rfl⟩⟩
  | succ s ih =>
    let S := eventuallyIn (tailRange L w (s + 1) c)
    have h : S.mkQ = 0 := barStep_ext fun c' a u => by
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      obtain ⟨m, hm⟩ := ih c' u
      refine ⟨max (w c) (max (w c') m), fun n hn => ?_⟩
      have hc : w c ≤ n := (le_max_left _ _).trans hn
      have hn' : max (w c') m ≤ n := (le_max_right _ _).trans hn
      have hc' : w c' ≤ n := (le_max_left _ _).trans hn'
      have hu := hm n ((le_max_right _ _).trans hn')
      rw [tailRange, dite_eq_left hc'] at hu
      obtain ⟨v, hv⟩ := hu
      rw [tailRange, dite_eq_left hc]
      refine ⟨barGen (C.fullSubcategory (fun d => w d ≤ n)) (barT ((I n).restrictLeft L) s)
        ⟨c, hc⟩ ⟨c', hc'⟩ a v, ?_⟩
      exact ((I n).pushBarT_gen (restrictedLeftId L w n) s
        ⟨c, hc⟩ ⟨c', hc'⟩ a v).trans (congrArg (barGen C (barT L s) c c' a) hv)
    exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun h x)

private noncomputable def layerRange (s n : ℕ) : Submodule k (barLayer M L s).V :=
  LinearMap.range ((I n).pushBarLayer (restrictedRightId M w n) (restrictedLeftId L w n) s).f

private theorem layer_eventuallyIn (s : ℕ) (x : (barLayer M L s).V) :
    x ∈ eventuallyIn (layerRange M L w s) := by
  let S := eventuallyIn (layerRange M L w s)
  have h : S.mkQ = 0 := layerW_ext fun c z u => by
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    obtain ⟨m, hm⟩ := tail_eventuallyIn L w s c u
    refine ⟨max (w c) m, fun n hn => ?_⟩
    have hc : w c ≤ n := (le_max_left _ _).trans hn
    have hu := hm n ((le_max_right _ _).trans hn)
    rw [tailRange, dite_eq_left hc] at hu
    obtain ⟨v, hv⟩ := hu
    refine ⟨layerGen ((I n).restrictRight M) (barT ((I n).restrictLeft L) s)
      ⟨c, hc⟩ z v, ?_⟩
    exact ((I n).pushBarLayer_gen (restrictedRightId M w n) (restrictedLeftId L w n)
      s ⟨c, hc⟩ z v).trans (congrArg (layerGen M (barT L s) c z) hv)
  exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun h x)

/-- A finite chain of the ground-field sewing is represented in every
sufficiently large full width stage (X l.2223–2224, 2244–2245).
Each individual word has finitely many vertices and each chain is a finite sum. -/
theorem fullBarInclusion_eventually_range (x : (barTensor M L).V) :
    ∃ n, ∀ m ≥ n, x ∈ LinearMap.range (fullBarInclusion (fun c => w c ≤ m) M L).f := by
  let S := eventuallyIn (fun m =>
    LinearMap.range (fullBarInclusion (fun c => w c ≤ m) M L).f)
  have h : S.mkQ = 0 := barTensor_ext fun s y => by
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    obtain ⟨n, hn⟩ := layer_eventuallyIn M L w s y
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨z, hz⟩ := hn m hm
    refine ⟨barLayerIncl ((I m).restrictRight M) ((I m).restrictLeft L) s z, ?_⟩
    exact ((I m).pushBarTensor_incl (restrictedRightId M w m) (restrictedLeftId L w m) s z).trans
      (congrArg (barLayerIncl M L s) hz)
  exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun h x)

open Classical in
private noncomputable def tailProjection (n : ℕ) :
    (s : ℕ) → (c : (C.fullSubcategory (fun d => w d ≤ n)).Obj) →
      (barT L s c.val).V →ₗ[k] (barT ((I n).restrictLeft L) s c).V
  | 0, _ => LinearMap.id
  | s + 1, c =>
    DirectSum.toModule k C.Obj _
      (fun d => if hd : w d ≤ n then
        (DirectSum.lof k (C.fullSubcategory (fun e => w e ≤ n)).Obj
          (fun d' => (C.Hom d'.val c.val).V ⊗[k]
            (barT ((I n).restrictLeft L) s d').V) ⟨d, hd⟩) ∘ₗ
          TensorProduct.map LinearMap.id (tailProjection n s ⟨d, hd⟩)
      else 0)

private theorem tailProjection_push (n : ℕ) (s : ℕ)
    (c : (C.fullSubcategory (fun d => w d ≤ n)).Obj)
    (x : (barT ((I n).restrictLeft L) s c).V) :
    tailProjection L w n s c (((I n).pushBarT (restrictedLeftId L w n) s c).f x) = x := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    let f := (tailProjection L w n (s + 1) c) ∘ₗ
      ((I n).pushBarT (restrictedLeftId L w n) (s + 1) c).f
    suffices h : f = LinearMap.id from LinearMap.congr_fun h x
    refine barStep_ext fun d a y => ?_
    change tailProjection L w n (s + 1) c
      (((I n).pushBarT (restrictedLeftId L w n) (s + 1) c).f
        (barGen _ _ c d a y)) = barGen _ _ c d a y
    erw [(I n).pushBarT_gen, barGen_apply, barGen_apply, tailProjection, DirectSum.toModule_lof,
      dite_eq_left d.property]
    erw [LinearMap.comp_apply, TensorProduct.map_tmul]
    exact congrArg (barGen _ (barT ((I n).restrictLeft L) s) c d a) (ih d y)

open Classical in
private noncomputable def layerProjection (n s : ℕ) : (barLayer M L s).V →ₗ[k]
    (barLayer ((I n).restrictRight M) ((I n).restrictLeft L) s).V :=
  DirectSum.toModule k C.Obj _ (fun c => if hc : w c ≤ n then
    (DirectSum.lof k (C.fullSubcategory (fun d => w d ≤ n)).Obj
      (fun d => (M.obj d.val).V ⊗[k] (barT ((I n).restrictLeft L) s d).V) ⟨c, hc⟩) ∘ₗ
        TensorProduct.map LinearMap.id (tailProjection L w n s ⟨c, hc⟩)
    else 0)

private theorem layerProjection_push (n s : ℕ)
    (x : (barLayer ((I n).restrictRight M) ((I n).restrictLeft L) s).V) :
    layerProjection M L w n s
      (((I n).pushBarLayer (restrictedRightId M w n) (restrictedLeftId L w n) s).f x) = x := by
  classical
  let f := layerProjection M L w n s ∘ₗ
    ((I n).pushBarLayer (restrictedRightId M w n) (restrictedLeftId L w n) s).f
  suffices h : f = LinearMap.id from LinearMap.congr_fun h x
  refine layerW_ext fun c z y => ?_
  change layerProjection M L w n s
    (((I n).pushBarLayer (restrictedRightId M w n) (restrictedLeftId L w n) s).f
      (layerGen ((I n).restrictRight M) (barT ((I n).restrictLeft L) s) c z y)) = _
  rw [(I n).pushBarLayer_gen]
  change layerProjection M L w n s
    (DirectSum.lof k C.Obj (fun d => (M.obj d).V ⊗[k] (barT L s d).V)
      c.val (z ⊗ₜ[k] ((I n).pushBarT (restrictedLeftId L w n) s c).f y)) = _
  erw [layerProjection, DirectSum.toModule_lof, dite_eq_left c.property, LinearMap.comp_apply,
    TensorProduct.map_tmul]
  exact congrArg (layerGen ((I n).restrictRight M) (barT ((I n).restrictLeft L) s) c z)
    (tailProjection_push L w n s c y)

/-- A full width stage includes injectively on chains. The linear left
inverse erases the words with an inadmissible vertex (X l.2223–2225, 2244–2245). -/
theorem fullBarInclusion_width_injective (n : ℕ) :
    Function.Injective (fullBarInclusion (fun c => w c ≤ n) M L).f := by
  let p : (barTensor M L).V →ₗ[k] (fullBar (fun c => w c ≤ n) M L).V :=
    DirectSum.lmap (layerProjection M L w n)
  have h : p ∘ₗ (fullBarInclusion (fun c => w c ≤ n) M L).f = LinearMap.id :=
    barTensor_ext fun s y => by
      change p (((I n).pushBarTensor (restrictedRightId M w n) (restrictedLeftId L w n)).f
        (barLayerIncl ((I n).restrictRight M) ((I n).restrictLeft L) s y)) = _
      rw [(I n).pushBarTensor_incl]
      exact (DirectSum.lmap_lof (layerProjection M L w n) s _).trans
        (congrArg (barLayerIncl ((I n).restrictRight M) ((I n).restrictLeft L) s)
          (layerProjection_push M L w n s y))
  exact (show Function.LeftInverse p (fullBarInclusion (fun c => w c ≤ n) M L).f
    from LinearMap.congr_fun h).injective

/-- The image of the full width stage as a graded subcomplex of the
original bar (X l.2223–2225, 2244–2245). -/
noncomputable def fullBarWidthSubcomplex (n : ℕ) : (barTensor M L).Subcomplex := by
  let f := fullBarInclusion (fun c => w c ≤ n) M L
  exact
    { carrier := LinearMap.range f.f
      sgn_mem := by
        rintro _ ⟨x, rfl⟩
        exact ⟨_, f.sgn_apply x⟩
      d_mem := by
        rintro _ ⟨x, rfl⟩
        exact ⟨_, f.comm_apply x⟩
      proj_mem := by
        rintro p _ ⟨x, rfl⟩
        exact ⟨_, f.proj_apply p x⟩ }

/-- The actual width subcomplexes increase with the width bound
(X l.2223–2225). -/
theorem fullBarWidthSubcomplex_mono :
    Monotone (fun n => (fullBarWidthSubcomplex M L w n).carrier) := by
  rintro n m h _ ⟨x, rfl⟩
  exact ⟨(fullBarMap M L (fun _ hc => hc.trans h)).f x,
    fullBarInclusion_map M L (fun _ hc => hc.trans h) x⟩

/-- On the image subcomplex the inclusion of a full width stage is bijective
on chains (X l.2223–2225). -/
noncomputable def fullBarToWidthSubcomplex (n : ℕ) :
    GComplex.Hom (fullBar (fun c => w c ≤ n) M L) (fullBarWidthSubcomplex M L w n).complex where
  f := (fullBarInclusion (fun c => w c ≤ n) M L).f.codRestrict
    (fullBarWidthSubcomplex M L w n).carrier (fun _ => LinearMap.mem_range_self _ _)
  comm := LinearMap.ext fun x => Subtype.ext ((fullBarInclusion (fun c => w c ≤ n) M L).comm_apply x)
  deg_le _ _ _ hx := (fullBarInclusion (fun c => w c ≤ n) M L).deg_le _ _ hx

/-- The actual width subcomplex computes the corresponding restricted sewing
(X l.2223–2225). -/
theorem fullBarToWidthSubcomplex_quasiIso (n : ℕ) :
    (fullBarToWidthSubcomplex M L w n).QuasiIso :=
  (fullBarToWidthSubcomplex M L w n).quasiIso_of_bijective
    ⟨fun _ _ h => fullBarInclusion_width_injective M L w n (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

end Width

/-- Inclusion of any full subcategory is injective on bar chains, by viewing
it as the zero stage of the indicator of its complement (X l.2027–2038). -/
theorem fullBarInclusion_injective : Function.Injective (fullBarInclusion P M L).f := by
  classical
  let w : C.Obj → ℕ := fun c => if P c then 0 else 1
  have h : (fun c => w c ≤ 0) = P := funext fun c => propext (by
    by_cases hc : P c <;> simp [w, hc])
  exact (congrArg (fun Q => Function.Injective (fullBarInclusion Q M L).f) h).mp
    (fullBarInclusion_width_injective M L w 0)

/-- Equivalent predicates give the same restricted sewing, with the
comparison induced by the given inclusion (X l.2027–2038). -/
theorem fullBarMap_quasiIso_of_iff {Q : C.Obj → Prop} (h : ∀ c, P c ↔ Q c) :
    (fullBarMap M L (fun c => (h c).mp)).QuasiIso := by
  let forward := fullBarMap M L (fun c => (h c).mp)
  let back := fullBarMap M L (fun c => (h c).mpr)
  apply forward.quasiIso_of_bijective
  constructor
  · intro x y he
    apply fullBarInclusion_injective P M L
    exact (fullBarInclusion_map M L (fun c => (h c).mp) x).symm.trans
      ((congrArg (fullBarInclusion Q M L).f he).trans
        (fullBarInclusion_map M L (fun c => (h c).mp) y))
  · intro y
    refine ⟨back.f y, fullBarInclusion_injective Q M L ?_⟩
    exact (fullBarInclusion_map M L (fun c => (h c).mp) (back.f y)).trans
      (fullBarInclusion_map M L (fun c => (h c).mpr) y)

end ExoticS4.DGCat
