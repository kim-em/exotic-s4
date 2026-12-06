/-
Objectwise quasi-isomorphisms on normalized cyclic traces.
X l.5868–5869, 5883–5898.
-/
module

public import ExoticS4.Lib.Homological.Kunneth
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Strict.TraceLengthBound
public import ExoticS4.Lib.Strict.TraceMap

/-!
# Invariance of the normalized trace

Over a field, a coefficient quasi-isomorphism stays a quasi-isomorphism
after tensoring with any string of reduced suspended arrows. The
cyclic differential only lowers length, so a cycle in the cone of
the induced trace map can be contracted from its highest length down.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open GComplex DGCat DirectSum TensorProduct

variable {k : Type} [Field k]

private theorem lmap_sumIncl {I : Type} {A B : I → GComplex k}
    (f : ∀ i, GComplex.Hom (A i) (B i)) (i : I) (x : (A i).V) :
    DirectSum.lmap (fun i => (f i).f) (sumIncl A i x) = sumIncl B i ((f i).f x) := by
  classical
  exact DirectSum.lmap_lof (fun i => (f i).f) i x

private def sumMap {I : Type} {A B : I → GComplex k}
    (f : ∀ i, GComplex.Hom (A i) (B i)) : GComplex.Hom (GComplex.sum I A) (GComplex.sum I B) where
  f := DirectSum.lmap fun i => (f i).f
  comm := by
    classical
    refine GComplex.sum_ext fun i x => ?_
    change DirectSum.lmap (fun i => (f i).f) ((GComplex.sum I A).d (sumIncl A i x)) =
      (GComplex.sum I B).d (DirectSum.lmap (fun i => (f i).f) (sumIncl A i x))
    rw [sum_d_incl, lmap_sumIncl, lmap_sumIncl, sum_d_incl, (f i).comm_apply]
  deg_le h q := by
    classical
    refine GComplex.sum_deg_le fun i x hx => ?_
    change DirectSum.lmap (fun i => (f i).f) (sumIncl A i x) ∈ (GComplex.sum I B).deg h q
    rw [lmap_sumIncl]
    exact sumIncl_mem B i ((f i).deg_le h q hx)

private theorem sumMap_quasiIso {I : Type} {A B : I → GComplex k}
    (f : ∀ i, GComplex.Hom (A i) (B i)) (hf : ∀ i, (f i).QuasiIso) :
    (sumMap f).QuasiIso := by
  apply Hom.quasiIso_of_acyclic_cone
  apply acyclic_of_cycles_bound
  classical
  intro z hz
  change (⨁ i, (A i).V) × (⨁ i, (B i).V) at z
  obtain ⟨u, v⟩ := z
  choose s hs using fun i => ((f i).acyclic_cone (hf i)).exists_contraction
  have hz' (i : I) : (cone (f i)).d (u i, v i) = 0 := by
    have hi := congrArg
      (fun w : (⨁ i, (A i).V) × (⨁ i, (B i).V) => (w.1 i, w.2 i)) hz
    rw [cone_d_apply] at hi ⊢
    exact hi
  let u' := DFinsupp.zipWith (fun i a b => (s i (a, b)).1)
    (fun i => congrArg Prod.fst (map_zero (s i))) u v
  let v' := DFinsupp.zipWith (fun i a b => (s i (a, b)).2)
    (fun i => congrArg Prod.snd (map_zero (s i))) u v
  have he (i : I) : (cone (f i)).d (s i (u i, v i)) = (u i, v i) := by
    simpa only [hz' i, map_zero, add_zero] using hs i (u i, v i)
  refine ⟨(u', v'), ?_⟩
  rw [cone_d_apply]
  refine Prod.ext (DFinsupp.ext fun i => ?_) (DFinsupp.ext fun i => ?_)
  · change (show (⨁ i, (A i).V) from -(GComplex.sum I A).d u') i = u i
    rw [DFinsupp.neg_apply]
    have h := he i
    rw [cone_d_apply] at h
    exact congrArg Prod.fst h
  · exact congrArg Prod.snd (he i)

private theorem tensorMap_quasiIso {A A' B B' : GComplex k} {f : GComplex.Hom A A'}
    {g : GComplex.Hom B B'} (hf : f.QuasiIso) (hg : g.QuasiIso) :
    (f.tensorMap g).QuasiIso := by
  apply (Function.Bijective.of_comp_iff _ (kunnethMap_bijective A B)).mp
  change Function.Bijective ((f.tensorMap g).mapH ∘ₗ kunnethMap A B)
  rw [kunnethMap_natural]
  exact (kunnethMap_bijective A' B').comp (TensorProduct.map_bijective hf hg)

variable {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)

private def tailComplexMap (a : C.Obj) : (n : ℕ) → (c : C.Obj) →
    GComplex.Hom (tailComplex P a n c) (tailComplex Q a n c)
  | 0, c => φ.app a c
  | n + 1, c => sumMap fun b =>
      (GComplex.Hom.id (reducedComplex C b c).shift).tensorMap (tailComplexMap a n b)

private theorem tailComplexMap_quasiIso (h : ∀ a b, (φ.app a b).QuasiIso) (a : C.Obj) :
    ∀ n c, (tailComplexMap φ a n c).QuasiIso
  | 0, c => h a c
  | n + 1, _ => sumMap_quasiIso _ fun b =>
      tensorMap_quasiIso ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id)
        (tailComplexMap_quasiIso h a n b)

private theorem tailEquiv_natural (a : C.Obj) (n : ℕ) (c : C.Obj)
    (x : (tailComplex P a n c).V) :
    tailEquiv Q a n c ((tailComplexMap φ a n c).f x) =
      tailMap φ a n c (tailEquiv P a n c x) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    apply DFinsupp.ext
    intro b
    let e (R : Bimodule C C) := TensorProduct.congr (LinearEquiv.refl k (Reduced C b c))
      (tailEquiv R a n b)
    let w := (show (⨁ j : C.Obj, Reduced C j c ⊗[k] (tailComplex P a n j).V) from x) b
    have h :
        (e Q).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (tailComplexMap φ a n b).f =
        TensorProduct.map LinearMap.id (tailMap φ a n b) ∘ₗ (e P).toLinearMap := by
      refine TensorProduct.ext' fun r t => ?_
      simp only [e, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.id_apply, ih]
    exact LinearMap.congr_fun h w

private theorem comp_quasiIso {A B D : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom B D} (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  change Function.Bijective (g.comp f).mapH
  have e : (g.comp f).mapH = g.mapH ∘ₗ f.mapH := LinearMap.ext (g.mapH_comp f)
  rw [e]
  exact hg.comp hf

private def normalizedTailMap (a : C.Obj) (n : ℕ) (c : C.Obj) :
    GComplex.Hom (normalizedTail P a n c) (normalizedTail Q a n c) :=
  (transportMap _ (tailEquiv Q a n c)).comp
    ((tailComplexMap φ a n c).comp (transportInv _ (tailEquiv P a n c)))

private theorem normalizedTailMap_f (a : C.Obj) (n : ℕ) (c : C.Obj) :
    (normalizedTailMap φ a n c).f = tailMap φ a n c := by
  apply LinearMap.ext
  intro x
  change tailEquiv Q a n c ((tailComplexMap φ a n c).f ((tailEquiv P a n c).symm x)) = _
  exact (tailEquiv_natural φ a n c _).trans
    (congrArg (tailMap φ a n c) ((tailEquiv P a n c).apply_symm_apply x))

private theorem normalizedTailMap_quasiIso (h : ∀ a b, (φ.app a b).QuasiIso)
    (a : C.Obj) (n : ℕ) (c : C.Obj) : (normalizedTailMap φ a n c).QuasiIso :=
  comp_quasiIso
    (comp_quasiIso ((transportInv _ (tailEquiv P a n c)).quasiIso_of_bijective
      (tailEquiv P a n c).symm.bijective) (tailComplexMap_quasiIso φ h a n c))
    ((transportMap _ (tailEquiv Q a n c)).quasiIso_of_bijective (tailEquiv Q a n c).bijective)

private def layerMapHom (n : ℕ) : GComplex.Hom (layerComplex P n) (layerComplex Q n) :=
  sumMap (fun a => normalizedTailMap φ a n a)

private theorem layerMapHom_f (n : ℕ) : (layerMapHom φ n).f = layerMap φ n :=
  congrArg DirectSum.lmap (funext fun a => normalizedTailMap_f φ a n a)

private theorem layerMapHom_quasiIso (h : ∀ a b, (φ.app a b).QuasiIso) (n : ℕ) :
    (layerMapHom φ n).QuasiIso :=
  sumMap_quasiIso _ fun a => normalizedTailMap_quasiIso φ h a n a

private def coneProj (n : ℕ) : (cone (mapHom φ)).V →ₗ[k] (cone (layerMapHom φ n)).V :=
  LinearMap.prodMap (DirectSum.component k ℕ (Layer P) n) (DirectSum.component k ℕ (Layer Q) n)

private def coneInsert (n : ℕ) : (cone (layerMapHom φ n)).V →ₗ[k] (cone (mapHom φ)).V :=
  LinearMap.prodMap (DirectSum.lof k ℕ (Layer P) n) (DirectSum.lof k ℕ (Layer Q) n)

private def coneFace (n : ℕ) :
    (cone (layerMapHom φ (n + 1))).V →ₗ[k] (cone (layerMapHom φ n)).V :=
  LinearMap.prodMap (-boundaryLayer P n) (boundaryLayer Q n)

private theorem coneProj_d (n : ℕ) (z : (cone (mapHom φ)).V) :
    coneProj φ n ((cone (mapHom φ)).d z) =
      (cone (layerMapHom φ n)).d (coneProj φ n z) + coneFace φ n (coneProj φ (n + 1) z) := by
  change Chains P × Chains Q at z
  rcases z with ⟨u, v⟩
  rw [cone_d_apply]
  change ((show Chains P from -(complex P).d u) n,
      (map φ u + (show Chains Q from (complex Q).d v)) n) =
    (show Layer P n × Layer Q n from (cone (layerMapHom φ n)).d (u n, v n)) +
      (-boundaryLayer P n (u (n + 1)), boundaryLayer Q n (v (n + 1)))
  rw [cone_d_apply, DFinsupp.neg_apply, DFinsupp.add_apply, d_apply_length, d_apply_length]
  rw [layerMapHom_f]
  exact Prod.ext (neg_add _ _) (add_assoc _ _ _).symm

private theorem coneProj_insert_same (n : ℕ) (z : (cone (layerMapHom φ n)).V) :
    coneProj φ n (coneInsert φ n z) = z :=
  Prod.ext (DirectSum.lof_apply k (M := Layer P) n z.1)
    (DirectSum.lof_apply k (M := Layer Q) n z.2)

private theorem coneProj_insert_ne {m n : ℕ} (h : m ≠ n) (z : (cone (layerMapHom φ m)).V) :
    coneProj φ n (coneInsert φ m z) = 0 :=
  Prod.ext (DFinsupp.single_eq_of_ne h.symm) (DFinsupp.single_eq_of_ne h.symm)

private theorem cone_cycle_bounds_of_cutoff (h : ∀ n, (layerMapHom φ n).QuasiIso)
    (N : ℕ) (z : (cone (mapHom φ)).V) (hz : (cone (mapHom φ)).d z = 0)
    (hs : ∀ n, N ≤ n → coneProj φ n z = 0) : ∃ y, (cone (mapHom φ)).d y = z := by
  induction N generalizing z with
  | zero =>
    have hzero : z = 0 :=
      Prod.ext (DFinsupp.ext fun n => congrArg Prod.fst (hs n (Nat.zero_le n)))
        (DFinsupp.ext fun n => congrArg Prod.snd (hs n (Nat.zero_le n)))
    exact ⟨0, (map_zero _).trans hzero.symm⟩
  | succ n ih =>
    have htop := coneProj_d φ n z
    rw [hz, hs (n + 1) le_rfl, map_zero, map_zero, add_zero] at htop
    obtain ⟨y, hy⟩ := ((layerMapHom φ n).acyclic_cone (h n)).cycle_bounds _ htop.symm
    let y' := coneInsert φ n y
    let z' := z - (cone (mapHom φ)).d y'
    have hz' : (cone (mapHom φ)).d z' = 0 := by
      change (cone (mapHom φ)).d (z - (cone (mapHom φ)).d y') = 0
      rw [map_sub, hz, GComplex.d_d, sub_zero]
    have hs' (m : ℕ) (hm : n ≤ m) : coneProj φ m z' = 0 := by
      change coneProj φ m (z - (cone (mapHom φ)).d y') = 0
      rw [map_sub, coneProj_d, coneProj_insert_ne φ (by omega : n ≠ m + 1) y,
        map_zero, add_zero]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [coneProj_insert_same, hy, sub_self]
      · rw [coneProj_insert_ne φ hlt.ne, map_zero, hs m hlt, sub_zero]
    obtain ⟨w, hw⟩ := ih z' hz' hs'
    exact ⟨w + y', (map_add _ _ _).trans (hw ▸ sub_add_cancel _ _)⟩

/-- Over a field, normalized cyclic chains preserve objectwise coefficient
quasi-isomorphisms, including the transported coefficients used by the
exchanged-cuff contraction (X l.5868–5869, 5883–5898). -/
theorem mapHom_quasiIso (h : ∀ a b, (φ.app a b).QuasiIso) : (mapHom φ).QuasiIso := by
  apply Hom.quasiIso_of_acyclic_cone
  apply acyclic_of_cycles_bound
  intro z hz
  obtain ⟨m, hm⟩ := exists_cutoff P z.1
  obtain ⟨n, hn⟩ := exists_cutoff Q z.2
  exact cone_cycle_bounds_of_cutoff φ (layerMapHom_quasiIso φ h) (max m n) z hz
    fun i hi => Prod.ext (hm i ((le_max_left m n).trans hi)) (hn i ((le_max_right m n).trans hi))

end ExoticS4.Strict.Trace
