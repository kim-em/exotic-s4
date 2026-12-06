/-
Finite additivity of the two-sided bar (X l.8141–8145, 8153–8155).
-/
module

public import ExoticS4.Lib.Homological.DGCat.TensorLeftCone
public import ExoticS4.Lib.Homological.RelativeBound

/-!
# Products of tested modules

Finite module products commute with bar testing. The two product projections
therefore remain jointly quasi-isomorphic after testing.
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

variable {k : Type} [CommRing k] {A B D E F : GComplex k}

/-- The componentwise bidegrees of a product form an internal direct sum. -/
theorem prod_isInternal (A B : GComplex k) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => (A.deg p.1 p.2).prod (B.deg p.1 p.2)) := by
  refine isInternal_of_proj _ (fun _ : ℤ × ℤ => A.V × B.V) id
    (fun p => LinearMap.prodMap (A.proj p) (B.proj p)) ?_ ?_ ?_
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    let S : Submodule k (A.V × B.V) := ⨆ p : ℤ × ℤ, (A.deg p.1 p.2).prod (B.deg p.1 p.2)
    have ha : (a, (0 : B.V)) ∈ S :=
      A.mem_of_deg_le (S.comap (LinearMap.inl k A.V B.V))
        (fun h q z hz => Submodule.mem_iSup_of_mem (h, q) ⟨hz, zero_mem _⟩) a
    have hb : ((0 : A.V), b) ∈ S :=
      B.mem_of_deg_le (S.comap (LinearMap.inr k A.V B.V))
        (fun h q z hz => Submodule.mem_iSup_of_mem (h, q) ⟨zero_mem _, hz⟩) b
    simpa using add_mem ha hb
  · rintro i p hne ⟨a, b⟩ ⟨ha, hb⟩
    exact Prod.ext (A.proj_of_mem_ne (r := i) (Ne.symm hne) ha)
      (B.proj_of_mem_ne (r := i) (Ne.symm hne) hb)
  · rintro ⟨a, b⟩ hz
    exact Prod.ext (A.eq_zero_of_proj a fun p => congrArg Prod.fst (hz p))
      (B.eq_zero_of_proj b fun p => congrArg Prod.snd (hz p))

/-- The binary product with componentwise differential and grading. -/
@[reducible] def prod (A B : GComplex k) : GComplex k where
  V := A.V × B.V
  deg h q := (A.deg h q).prod (B.deg h q)
  d := LinearMap.prodMap A.d B.d
  sgn := LinearMap.prodMap A.sgn B.sgn
  isInternal := prod_isInternal A B
  d_sq := by ext x <;> simp
  d_deg _ _ _ hx := ⟨A.d_deg _ _ _ hx.1, B.d_deg _ _ _ hx.2⟩
  sgn_deg h q x hx := Prod.ext (A.sgn_deg h q x.1 hx.1) (B.sgn_deg h q x.2 hx.2)

/-- Pair two chain maps with a common source. -/
def Hom.prodMk (f : Hom A B) (g : Hom A D) : Hom A (B.prod D) where
  f := LinearMap.prod f.f g.f
  comm := LinearMap.ext fun x => Prod.ext (f.comm_apply x) (g.comm_apply x)
  deg_le h q _ hx := ⟨f.deg_le h q hx, g.deg_le h q hx⟩

/-- Project onto the first factor of a product of complexes. -/
def Hom.fst (A B : GComplex k) : Hom (A.prod B) A where
  f := LinearMap.fst k A.V B.V
  comm := rfl
  deg_le _ _ _ hx := hx.1

/-- Project onto the second factor of a product of complexes. -/
def Hom.snd (A B : GComplex k) : Hom (A.prod B) B where
  f := LinearMap.snd k A.V B.V
  comm := rfl
  deg_le _ _ _ hx := hx.2

/-- Include the first factor into a product of complexes. -/
def Hom.inl (A B : GComplex k) : Hom A (A.prod B) where
  f := LinearMap.inl k A.V B.V
  comm := by ext <;> simp
  deg_le _ _ _ hx := ⟨hx, zero_mem _⟩

/-- Include the second factor into a product of complexes. -/
def Hom.inr (A B : GComplex k) : Hom B (A.prod B) where
  f := LinearMap.inr k A.V B.V
  comm := by ext <;> simp
  deg_le _ _ _ hx := ⟨zero_mem _, hx⟩

/-- The cohomology of a product is the product of the cohomologies. -/
theorem prod_jointlyQuasiIso (A B : GComplex k) :
    JointlyQuasiIso (Hom.fst A B) (Hom.snd A B) := by
  constructor
  · apply (injective_iff_map_eq_zero (f := LinearMap.prod
      (Hom.fst A B).mapH (Hom.snd A B).mapH)).mpr
    intro ξ hξ
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := exists_cls ξ
    have hx : A.d x = 0 := congrArg Prod.fst hxy
    have hy : B.d y = 0 := congrArg Prod.snd hxy
    have h₁ : A.cls x hx = 0 := congrArg Prod.fst hξ
    have h₂ : B.cls y hy = 0 := congrArg Prod.snd hξ
    obtain ⟨x', h₁⟩ := (cls_eq_zero_iff_exists A x hx).mp h₁
    obtain ⟨y', h₂⟩ := (cls_eq_zero_iff_exists B y hy).mp h₂
    exact (cls_eq_zero_iff_exists _ _ _).mpr ⟨(x', y'), Prod.ext h₁ h₂⟩
  · rintro ⟨ξ, η⟩
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    obtain ⟨y, hy, rfl⟩ := exists_cls η
    exact ⟨(A.prod B).cls (x, y) (Prod.ext hx hy), rfl⟩

theorem jointlyQuasiIso_iff_prodMk {f : Hom A B} {g : Hom A D} :
    JointlyQuasiIso f g ↔ (f.prodMk g).QuasiIso := by
  let p := LinearMap.prod (Hom.fst B D).mapH (Hom.snd B D).mapH
  have hp : Function.Bijective p := prod_jointlyQuasiIso B D
  have he (ξ : A.H) : p ((f.prodMk g).mapH ξ) = (f.mapH ξ, g.mapH ξ) := by
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    rfl
  exact ⟨fun h => ⟨fun x y e => h.1 ((he x).symm.trans ((congrArg p e).trans (he y))),
    fun y => let ⟨x, hx⟩ := h.2 (p y); ⟨x, hp.1 ((he x).trans hx)⟩⟩,
    fun h => ⟨fun x y e => h.1 (hp.1 ((he x).trans (e.trans (he y).symm))),
      fun y => let ⟨a, ha⟩ := hp.2 y
               let ⟨x, hx⟩ := h.2 a
               ⟨x, (he x).symm.trans (by rw [hx, ha])⟩⟩⟩

theorem JointlyQuasiIso.comp {f : Hom A B} {g : Hom A D} (h : JointlyQuasiIso f g)
    {v : Hom E A} (hv : v.QuasiIso) : JointlyQuasiIso (f.comp v) (g.comp v) := by
  have he : (fun ξ => ((f.comp v).mapH ξ, (g.comp v).mapH ξ)) =
      (fun ξ => (f.mapH ξ, g.mapH ξ)) ∘ v.mapH :=
    funext fun ξ => Prod.ext (Hom.mapH_comp f v ξ) (Hom.mapH_comp g v ξ)
  unfold JointlyQuasiIso
  rw [he]
  exact Function.Bijective.comp h hv

/-- A jointly quasi-isomorphic pair can be cancelled against another one
when both coordinates factor through it. -/
theorem JointlyQuasiIso.cancel_pair {f : Hom A B} {g : Hom A D}
    {f' : Hom A E} {g' : Hom A F} (h : JointlyQuasiIso f g)
    (h' : JointlyQuasiIso f' g') (v : Hom B E) (w : Hom D F)
    (hv : ∀ ξ, v.mapH (f.mapH ξ) = f'.mapH ξ)
    (hw : ∀ ξ, w.mapH (g.mapH ξ) = g'.mapH ξ) :
    v.QuasiIso ∧ w.QuasiIso := by
  have hb : Function.Bijective (Prod.map v.mapH w.mapH) := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := h.2 x
      obtain ⟨b, rfl⟩ := h.2 y
      obtain rfl : a = b := h'.1 (Prod.ext
        ((hv a).symm.trans ((congrArg Prod.fst hxy).trans (hv b)))
        ((hw a).symm.trans ((congrArg Prod.snd hxy).trans (hw b))))
      rfl
    · intro x
      obtain ⟨a, ha⟩ := h'.2 x
      exact ⟨(f.mapH a, g.mapH a), (Prod.ext (hv a) (hw a)).trans ha⟩
  exact ⟨⟨fun x y hxy => congrArg Prod.fst (hb.1 (a₁ := (x, 0)) (a₂ := (y, 0))
      (Prod.ext hxy rfl)), fun x => let ⟨p, hp⟩ := hb.2 (x, 0); ⟨p.1, congrArg Prod.fst hp⟩⟩,
    ⟨fun x y hxy => congrArg Prod.snd (hb.1 (a₁ := (0, x)) (a₂ := (0, y))
      (Prod.ext rfl hxy)), fun y => let ⟨p, hp⟩ := hb.2 (0, y); ⟨p.2, congrArg Prod.snd hp⟩⟩⟩

end GComplex

namespace DGCat

open GComplex TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Binary product of two left modules with componentwise action. -/
def LeftModule.prod (L P : C.LeftModule) : C.LeftModule where
  obj a := (L.obj a).prod (P.obj a)
  act a b := ((L.act a b).comp ((Hom.id _).tensorMap (Hom.fst _ _))).prodMk
    ((P.act a b).comp ((Hom.id _).tensorMap (Hom.snd _ _)))
  id_act a x := Prod.ext (L.id_act a x.1) (P.id_act a x.2)
  act_act a b c f g x := Prod.ext (L.act_act a b c f g x.1) (P.act_act a b c f g x.2)

/-- Project onto the first factor of a product of left modules. -/
def LeftModule.prodFst (L P : C.LeftModule) : (L.prod P).Hom L :=
  ⟨fun _ => Hom.fst _ _, fun _ _ _ _ => rfl⟩

/-- Project onto the second factor of a product of left modules. -/
def LeftModule.prodSnd (L P : C.LeftModule) : (L.prod P).Hom P :=
  ⟨fun _ => Hom.snd _ _, fun _ _ _ _ => rfl⟩

/-- Include the first factor into a product of left modules. -/
def LeftModule.prodInl (L P : C.LeftModule) : L.Hom (L.prod P) where
  app _ := Hom.inl _ _
  natural a b f x := by
    change (L.actL a b f x, (0 : (P.obj b).V)) = (L.actL a b f x, P.actL a b f 0)
    rw [map_zero]

/-- Include the second factor into a product of left modules. -/
def LeftModule.prodInr (L P : C.LeftModule) : P.Hom (L.prod P) where
  app _ := Hom.inr _ _
  natural a b f x := by
    change ((0 : (L.obj b).V), P.actL a b f x) = (L.actL a b f 0, P.actL a b f x)
    rw [map_zero]

/-- Pair two left-module maps with a common source. -/
def LeftModule.Hom.prodMk {L P Q : C.LeftModule} (v : L.Hom P) (w : L.Hom Q) :
    L.Hom (P.prod Q) :=
  ⟨fun a => (v.app a).prodMk (w.app a),
    fun a b f x => Prod.ext (v.natural a b f x) (w.natural a b f x)⟩

/-- Binary product of two right modules with componentwise action. -/
def RightModule.prod (M P : C.RightModule) : C.RightModule where
  obj a := (M.obj a).prod (P.obj a)
  act a b := ((M.act a b).comp ((Hom.fst _ _).tensorMap (Hom.id _))).prodMk
    ((P.act a b).comp ((Hom.snd _ _).tensorMap (Hom.id _)))
  act_id a x := Prod.ext (M.act_id a x.1) (P.act_id a x.2)
  act_act a b c f g x := Prod.ext (M.act_act a b c f g x.1) (P.act_act a b c f g x.2)

/-- Project onto the first factor of a product of right modules. -/
def RightModule.prodFst (M P : C.RightModule) : (M.prod P).Hom M :=
  ⟨fun _ => Hom.fst _ _, fun _ _ _ _ => rfl⟩

/-- Project onto the second factor of a product of right modules. -/
def RightModule.prodSnd (M P : C.RightModule) : (M.prod P).Hom P :=
  ⟨fun _ => Hom.snd _ _, fun _ _ _ _ => rfl⟩

/-- Include the first factor into a product of right modules. -/
def RightModule.prodInl (M P : C.RightModule) : M.Hom (M.prod P) where
  app _ := Hom.inl _ _
  natural a b f x := by
    change (M.actR a b x f, (0 : (P.obj a).V)) = (M.actR a b x f, P.actR a b 0 f)
    simp [RightModule.actR]

/-- Include the second factor into a product of right modules. -/
def RightModule.prodInr (M P : C.RightModule) : P.Hom (M.prod P) where
  app _ := Hom.inr _ _
  natural a b f x := by
    change ((0 : (M.obj a).V), P.actR a b x f) = (M.actR a b 0 f, P.actR a b x f)
    simp [RightModule.actR]

/-- Pair two right-module maps with a common source. -/
def RightModule.Hom.prodMk {M P Q : C.RightModule} (v : M.Hom P) (w : M.Hom Q) :
    M.Hom (P.prod Q) :=
  ⟨fun a => (v.app a).prodMk (w.app a),
    fun a b f x => Prod.ext (v.natural a b f x) (w.natural a b f x)⟩


private theorem mapT_add {L P : C.LeftModule}
    (g h : ∀ a, (L.obj a).V →ₗ[k] (P.obj a).V) (n : ℕ) (a : C.Obj) :
    mapT false (g + h) n a = mapT false g n a + mapT false h n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    refine barStep_ext fun b f x => ?_
    change mapStep false (mapT false (g + h) n) a _ =
      (mapStep false (mapT false g n) a + mapStep false (mapT false h n) a) _
    rw [LinearMap.add_apply, mapStep_gen, mapStep_gen, mapStep_gen, ih,
      LinearMap.add_apply, map_add]

private theorem barMapV_add (M : C.RightModule) {L P : C.LeftModule}
    (g h : ∀ a, (L.obj a).V →ₗ[k] (P.obj a).V) :
    barMapV false M (g + h) = barMapV false M g + barMapV false M h := by
  refine barTensor_ext fun s x => ?_
  rw [LinearMap.add_apply, barMapV_incl, barMapV_incl, barMapV_incl, ← map_add]
  congr 1
  suffices he : mapLayer false M (g + h) s = mapLayer false M g s + mapLayer false M h s from
    LinearMap.congr_fun he x
  refine layerW_ext fun c m t => ?_
  change mapLayerW false M (mapT false (g + h) s) _ =
    (mapLayerW false M (mapT false g s) + mapLayerW false M (mapT false h s)) _
  rw [LinearMap.add_apply, mapLayerW_gen, mapLayerW_gen, mapLayerW_gen, mapT_add,
    LinearMap.add_apply, map_add]

private theorem barMapV_comp_even (M : C.RightModule) {L P Q : C.LeftModule}
    (g : ∀ a, (P.obj a).V →ₗ[k] (Q.obj a).V) (h : ∀ a, (L.obj a).V →ₗ[k] (P.obj a).V) :
    barMapV false M g ∘ₗ barMapV false M h = barMapV false M (fun a => g a ∘ₗ h a) :=
  LinearMap.ext (barMapV_comp false false M g h)

private theorem jointlyQuasiIso_of_inverse {A B D : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom A D) (i : B.V →ₗ[k] A.V) (j : D.V →ₗ[k] A.V)
    (h : i ∘ₗ f.f + j ∘ₗ g.f = LinearMap.id)
    (h₁ : f.f ∘ₗ i = LinearMap.id) (h₂ : g.f ∘ₗ i = 0)
    (h₃ : f.f ∘ₗ j = 0) (h₄ : g.f ∘ₗ j = LinearMap.id) : JointlyQuasiIso f g := by
  apply jointlyQuasiIso_iff_prodMk.mpr
  apply Hom.quasiIso_of_bijective
  refine ⟨?_, ?_⟩
  · apply Function.LeftInverse.injective (g := i.coprod j)
    intro x
    exact LinearMap.congr_fun h x
  · rintro ⟨y, z⟩
    refine ⟨i y + j z, Prod.ext ?_ ?_⟩
    · change f.f (i y + j z) = y
      rw [map_add, ← LinearMap.comp_apply, h₁, ← LinearMap.comp_apply, h₃]
      simp
    · change g.f (i y + j z) = z
      rw [map_add, ← LinearMap.comp_apply, h₂, ← LinearMap.comp_apply, h₄]
      simp

/-- Testing a binary product of left modules gives the product of the tests
(X l.8141–8145). -/
theorem barMap_prod_jointlyQuasiIso (T : C.RightModule) (L P : C.LeftModule) :
    JointlyQuasiIso (barMap T (L.prodFst P)) (barMap T (L.prodSnd P)) := by
  apply jointlyQuasiIso_of_inverse _ _ (barMap T (L.prodInl P)).f (barMap T (L.prodInr P)).f
  all_goals
    simp only [barMap, barMapV_comp_even, ← barMapV_add]
  · rw [show (fun a => ((L.prodInl P).app a).f ∘ₗ ((L.prodFst P).app a).f) +
        (fun a => ((L.prodInr P).app a).f ∘ₗ ((L.prodSnd P).app a).f) =
        (fun _ => LinearMap.id) by
      funext a
      ext x
      rcases x with ⟨x, y⟩
      exact Prod.ext (add_zero _) (zero_add _)]
    exact LinearMap.ext (barMapV_id T)
  · exact LinearMap.ext (barMapV_id T)
  · exact LinearMap.ext (barMapV_zero false T)
  · exact LinearMap.ext (barMapV_zero false T)
  · exact LinearMap.ext (barMapV_id T)

/-- Testing a binary product of right modules gives the product of the tests
(X l.8153–8155). -/
theorem barMapRight_prod_jointlyQuasiIso (M P : C.RightModule) (L : C.LeftModule) :
    JointlyQuasiIso (barMapRight (M.prodFst P) L) (barMapRight (M.prodSnd P) L) := by
  apply jointlyQuasiIso_of_inverse _ _
    (barMapRight (M.prodInl P) L).f (barMapRight (M.prodInr P) L).f
  all_goals
    rw [Strict.Bimodule.barMapRight_first, Strict.Bimodule.barMapRight_first]
    simp only [Strict.Bimodule.barMapRight_first, barMapFirst_comp, ← barMapFirst_add]
  · rw [show (fun a => ((M.prodInl P).app a).f ∘ₗ ((M.prodFst P).app a).f) +
        (fun a => ((M.prodInr P).app a).f ∘ₗ ((M.prodSnd P).app a).f) =
        (fun _ => LinearMap.id) by
      funext a
      ext x
      rcases x with ⟨x, y⟩
      exact Prod.ext (add_zero _) (zero_add _)]
    exact barMapFirst_id _ L
  · exact barMapFirst_id _ L
  · exact (barMapFirstLinear (M := M) (M' := P) L).map_zero
  · exact (barMapFirstLinear (M := P) (M' := M) L).map_zero
  · exact barMapFirst_id _ L

variable {K : Type} [Field K] {A : DGCat K}

/-- The bar preserves joint quasi-isomorphisms of left modules objectwise
(X l.8141–8145). -/
theorem barMap_jointlyQuasiIso (T : A.RightModule) {L P Q : A.LeftModule}
    (v : L.Hom P) (w : L.Hom Q)
    (h : ∀ a, JointlyQuasiIso (v.app a) (w.app a)) :
    JointlyQuasiIso (barMap T v) (barMap T w) := by
  have hv : (barMap T (v.prodMk w)).QuasiIso :=
    barMap_quasiIso T _ fun a => jointlyQuasiIso_iff_prodMk.mp (h a)
  have hj := (barMap_prod_jointlyQuasiIso T P Q).comp hv
  unfold JointlyQuasiIso at hj ⊢
  convert hj using 1
  funext ξ
  congr 1 <;> apply Hom.mapH_congr <;> intro x <;>
    simp only [Hom.comp, LinearMap.comp_apply, barMap_f, barMapV_comp] <;> rfl

/-- The bar preserves joint quasi-isomorphisms of right modules objectwise
(X l.8153–8155). -/
theorem barMapRight_jointlyQuasiIso {L P Q : A.RightModule}
    (v : L.Hom P) (w : L.Hom Q)
    (h : ∀ a, JointlyQuasiIso (v.app a) (w.app a)) (T : A.LeftModule) :
    JointlyQuasiIso (barMapRight v T) (barMapRight w T) := by
  have hv : (barMapRight (v.prodMk w) T).QuasiIso :=
    barMapRight_quasiIso _ T fun a => jointlyQuasiIso_iff_prodMk.mp (h a)
  have hj := (barMapRight_prod_jointlyQuasiIso P Q T).comp hv
  unfold JointlyQuasiIso at hj ⊢
  convert hj using 1
  funext ξ
  exact Prod.ext (Hom.mapH_congr (fun x => (barMapRight_comp _ _ v (fun _ _ => rfl) T x).symm) ξ)
    (Hom.mapH_congr (fun x => (barMapRight_comp _ _ w (fun _ _ => rfl) T x).symm) ξ)

end DGCat

end ExoticS4
