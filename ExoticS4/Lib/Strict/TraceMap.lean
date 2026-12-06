/-
Functoriality, cyclic balance, and balanced evaluations on normalized strict traces, Route S K.9.
F l.254-266, 2564-2576, 2591-2595; X l.1752-1756, 5857-5864.
-/
module

public import ExoticS4.Lib.Strict.TraceComplex

/-!
# Functoriality and cyclic balance of `Trace.complex`

This file constructs the functorial chain map `Trace.mapHom` on `Trace.complex`
induced by any strict bimodule map `φ : Bimodule.Hom P Q`, proves the length-zero
and length-one differential formulas (exhibiting the signed cyclic balance
`[f • x] = (-1)^{|f||x|} [x • f]` in Hochschild cohomology), and defines
`BalancedEval.chainMap` out of `Trace.complex P` for any strictly balanced dg
evaluation on diagonal coefficients.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open TensorProduct DirectSum DGCat

variable {k : Type} [CommRing k] {C : DGCat k} (P : Bimodule C C)

/-! ### Functoriality on strict bimodule maps -/

section Functoriality

variable {P} {Q R : Bimodule C C}

/-- Lift a strict bimodule map to unnormalized cyclic layers. -/
def rawLayerMap (φ : Bimodule.Hom P Q) (n : ℕ) : RawLayer P n →ₗ[k] RawLayer Q n :=
  DirectSum.lmap fun a => mapT false (L := P.left a) (L' := Q.left a)
    (fun c => ((φ.left a).app c).f) n a

/-- Lift a strict bimodule map to the unnormalized direct-sum realization. -/
def rawMap (φ : Bimodule.Hom P Q) : RawChains P →ₗ[k] RawChains Q :=
  DirectSum.lmap fun n => rawLayerMap φ n

theorem normalizeTail_mapT (φ : Bimodule.Hom P Q) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj),
      normalizeTail Q a n c ∘ₗ
          mapT false (L := P.left a) (L' := Q.left a) (fun d => ((φ.left a).app d).f) n c =
        tailMap φ a n c ∘ₗ normalizeTail P a n c
  | 0, _ => rfl
  | n + 1, c => by
    refine barStep_ext fun b f y => ?_
    change normalizeTail Q a (n + 1) c
      (mapStep false (mapT false (L := P.left a) (L' := Q.left a)
        (fun d => ((φ.left a).app d).f) n) c (barGen C (barT (P.left a) n) c b f y)) =
      tailMap φ a (n + 1) c (normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c b f y))
    have ih := LinearMap.congr_fun (normalizeTail_mapT φ a n b) y
    simp only [LinearMap.comp_apply] at ih
    rw [mapStep_gen, spar_false, normalizeTail_gen, normalizeTail_gen, ih]
    classical
    exact (DirectSum.lmap_lof (fun b₁ => TensorProduct.map
      (LinearMap.id : Reduced C b₁ c →ₗ[k] Reduced C b₁ c) (tailMap φ a n b₁)) b
      (reduce C b c f ⊗ₜ normalizeTail P a n b y)).symm

theorem normalizeLayer_rawLayerMap (φ : Bimodule.Hom P Q) (n : ℕ) :
    normalizeLayer Q n ∘ₗ rawLayerMap φ n = layerMap φ n ∘ₗ normalizeLayer P n := by
  change (DirectSum.lmap fun a => normalizeTail Q a n a) ∘ₗ
      (DirectSum.lmap fun a =>
        mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n a) =
    (DirectSum.lmap fun a => tailMap φ a n a) ∘ₗ (DirectSum.lmap fun a => normalizeTail P a n a)
  rw [← DirectSum.lmap_comp, ← DirectSum.lmap_comp]
  exact congrArg DirectSum.lmap (funext fun a => normalizeTail_mapT φ a n a)

theorem normalize_rawMap (φ : Bimodule.Hom P Q) :
    normalize Q ∘ₗ rawMap φ = map φ ∘ₗ normalize P := by
  change (DirectSum.lmap fun n => normalizeLayer Q n) ∘ₗ (DirectSum.lmap fun n => rawLayerMap φ n) =
    (DirectSum.lmap fun n => layerMap φ n) ∘ₗ (DirectSum.lmap fun n => normalizeLayer P n)
  rw [← DirectSum.lmap_comp, ← DirectSum.lmap_comp]
  exact congrArg DirectSum.lmap (funext fun n => normalizeLayer_rawLayerMap φ n)

open Classical in
theorem rawLayerMap_incl (φ : Bimodule.Hom P Q) (n : ℕ) (a : C.Obj)
    (z : (barT (P.left a) n a).V) :
    rawLayerMap φ n (GComplex.sumIncl (fun a => barT (P.left a) n a) a z) =
      GComplex.sumIncl (fun a => barT (Q.left a) n a) a
        (mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n a z) :=
  DirectSum.lmap_lof
    (fun a => mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n a) a z

theorem rawLayerMap_d (φ : Bimodule.Hom P Q) (n : ℕ) (x : RawLayer P n) :
    (rawLayerComplex Q n).d (rawLayerMap φ n x) =
      rawLayerMap φ n ((rawLayerComplex P n).d x) := by
  refine GComplex.sum_ext (f := (rawLayerComplex Q n).d ∘ₗ rawLayerMap φ n)
    (g := rawLayerMap φ n ∘ₗ (rawLayerComplex P n).d) (fun a z => ?_) |>
    fun h => LinearMap.congr_fun h x
  have hd := mapT_d false (L := P.left a) (L' := Q.left a)
    (fun c => ((φ.left a).app c).f) (fun _ => 0)
    (fun c y => by
      change ((Q.left a).obj c).d (((φ.left a).app c).f y) -
        sg false • ((φ.left a).app c).f (((P.left a).obj c).d y) = 0
      rw [sg_false, one_smul, ((φ.left a).app c).comm_apply y, sub_self]) n a z
  simp only [sg_false, one_smul, mapT_zero, sub_eq_zero] at hd
  exact ((congrArg (rawLayerComplex Q n).d (rawLayerMap_incl φ n a z)).trans
    (GComplex.sum_d_incl (fun a => barT (Q.left a) n a) a _)).trans
    ((congrArg (GComplex.sumIncl (fun a => barT (Q.left a) n a) a) hd).trans
      ((rawLayerMap_incl φ n a ((barT (P.left a) n a).d z)).symm.trans
        (congrArg (rawLayerMap φ n)
          (GComplex.sum_d_incl (fun a => barT (P.left a) n a) a z).symm)))

theorem rawLayerMap_mem (φ : Bimodule.Hom P Q) (n : ℕ) {h q : ℤ}
    {x : RawLayer P n} (hx : x ∈ (rawLayerComplex P n).deg h q) :
    rawLayerMap φ n x ∈ (rawLayerComplex Q n).deg h q := by
  refine (GComplex.sum_deg_le (S := ((rawLayerComplex Q n).deg h q).comap (rawLayerMap φ n))
    fun a y hy => ?_) hx
  change rawLayerMap φ n (GComplex.sumIncl (fun a => barT (P.left a) n a) a y) ∈
    (rawLayerComplex Q n).deg h q
  rw [rawLayerMap_incl]
  have hmem := mapT_deg false 0 (L := P.left a) (L' := Q.left a)
    (fun c => ((φ.left a).app c).f)
    (fun c h₀ q₀ z hz => by
      rw [add_zero]
      exact ((φ.left a).app c).deg_le h₀ q₀ hz) n a h q y hy
  rw [add_zero] at hmem
  exact GComplex.sumIncl_mem (fun a => barT (Q.left a) n a) a hmem

/-- Open-tail functoriality as a bigraded chain map. -/
def rawTailMapHom (φ : Bimodule.Hom P Q) (a : C.Obj) (n : ℕ) (b : C.Obj) :
    GComplex.Hom (barT (P.left a) n b) (barT (Q.left a) n b) where
  f := mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n b
  comm := LinearMap.ext fun z => by
    have hd := mapT_d false (L := P.left a) (L' := Q.left a)
      (fun c => ((φ.left a).app c).f) (fun _ => 0)
      (fun c y => by
        change ((Q.left a).obj c).d (((φ.left a).app c).f y) -
          sg false • ((φ.left a).app c).f (((P.left a).obj c).d y) = 0
        rw [sg_false, one_smul, ((φ.left a).app c).comm_apply y, sub_self]) n b z
    simp only [sg_false, one_smul, mapT_zero, sub_eq_zero] at hd
    exact hd.symm
  deg_le h q z hz := by
    have hm := mapT_deg false 0 (L := P.left a) (L' := Q.left a)
      (fun c => ((φ.left a).app c).f)
      (fun c h₀ q₀ w hw => by
        rw [add_zero]
        exact ((φ.left a).app c).deg_le h₀ q₀ hw) n b h q z hz
    rwa [add_zero] at hm

theorem rawLayerMap_boundary (φ : Bimodule.Hom P Q) (n : ℕ) :
    rawBoundaryLayer Q n ∘ₗ rawLayerMap φ (n + 1) =
      rawLayerMap φ n ∘ₗ rawBoundaryLayer P n := by
  refine rawPositive_ext P n fun a b f y => ?_
  change rawBoundaryLayer Q n (rawLayerMap φ (n + 1) (rawGen P n a b f y)) =
    rawLayerMap φ n (rawBoundaryLayer P n (rawGen P n a b f y))
  have hgen : rawLayerMap φ (n + 1) (rawGen P n a b f y) =
      rawGen Q n a b f
        (mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n b y) :=
    (rawLayerMap_incl φ (n + 1) a (barGen C (barT (P.left a) n) a b f y)).trans
      (congrArg (GComplex.sumIncl (fun a => barT (Q.left a) (n + 1) a) a)
        (mapStep_gen false
          (mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n) a b f y))
  have hnon : rawNoncyclic Q n (rawGen Q n a b f
      (mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n b y)) =
      rawLayerMap φ n (rawNoncyclic P n (rawGen P n a b f y)) := by
    have hface := mapT_face false (L := P.left a) (L' := Q.left a)
      (fun c => ((φ.left a).app c).f) (fun d e g z => φ.natural_left a d e g z)
      n a (barGen C (barT (P.left a) n) a b f y)
    simp only [sg_false, one_smul] at hface
    have hstep : barGen C (barT (Q.left a) n) a b f
        (mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n b y) =
        mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) (n + 1) a
          (barGen C (barT (P.left a) n) a b f y) :=
      (mapStep_gen false
        (mapT false (L := P.left a) (L' := Q.left a)
          (fun c => ((φ.left a).app c).f) n) a b f y).symm
    exact (rawNoncyclic_gen Q n a b f _).trans
      ((congrArg (GComplex.sumIncl (fun a => barT (Q.left a) n a) a)
        ((congrArg (barFace (Q.left a) n a) hstep).trans hface.symm)).trans
        ((rawLayerMap_incl φ n a _).symm.trans
          (congrArg (rawLayerMap φ n) (rawNoncyclic_gen P n a b f y).symm)))
  have hrot : rawRotate Q n a b
      (f ⊗ₜ mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n b y) =
      mapT false (L := P.left b) (L' := Q.left b) (fun c => ((φ.left b).app c).f) n b
        (rawRotate P n a b (f ⊗ₜ y)) := by
    have hkos : GComplex.koszul (C.Hom b a) (barT (Q.left a) n b)
        (f ⊗ₜ mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n b y) =
        TensorProduct.map (rawTailMapHom φ a n b).f LinearMap.id
          (GComplex.koszul (C.Hom b a) (barT (P.left a) n b) (f ⊗ₜ y)) :=
      LinearMap.congr_fun
        (GComplex.koszul_natural (GComplex.Hom.id (C.Hom b a)) (rawTailMapHom φ a n b)) (f ⊗ₜ y)
    have hlift : TensorProduct.lift (rawRightTail Q b a n b) ∘ₗ
        TensorProduct.map (rawTailMapHom φ a n b).f LinearMap.id =
        mapT false (L := P.left b) (L' := Q.left b) (fun c => ((φ.left b).app c).f) n b ∘ₗ
          TensorProduct.lift (rawRightTail P b a n b) := by
      refine TensorProduct.ext' fun z u => ?_
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lift.tmul]
      change rawRightTail Q b a n b
        (mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n b z) u =
        mapT false (L := P.left b) (L' := Q.left b) (fun c => ((φ.left b).app c).f) n b
          (rawRightTail P b a n b z u)
      rw [rawRightTail_apply, rawRightTail_apply,
        mapT_comp false false (L := P.left a) (L' := Q.left a) (L'' := Q.left b),
        mapT_comp false false (L := P.left a) (L' := P.left b) (L'' := Q.left b)]
      have hnat : (fun c => (((Q.right c).actR b a).flip u :
            ((Q.left a).obj c).V →ₗ[k] ((Q.left b).obj c).V) ∘ₗ ((φ.left a).app c).f) =
          (fun c => ((φ.left b).app c).f ∘ₗ ((P.right c).actR b a).flip u) :=
        funext fun c => LinearMap.ext fun w => (φ.natural_right b a c w u).symm
      exact congrArg (fun fn => mapT false (L := P.left a) (L' := Q.left b) fn n b z) hnat
    exact (congrArg (TensorProduct.lift (rawRightTail Q b a n b)) hkos).trans
      (LinearMap.congr_fun hlift (GComplex.koszul (C.Hom b a) (barT (P.left a) n b) (f ⊗ₜ y)))
  have hcyc : rawCyclic Q n (rawGen Q n a b f
      (mapT false (L := P.left a) (L' := Q.left a) (fun c => ((φ.left a).app c).f) n b y)) =
      rawLayerMap φ n (rawCyclic P n (rawGen P n a b f y)) :=
    (rawCyclic_gen Q n a b f _).trans
      ((congrArg Neg.neg
        ((congrArg (GComplex.sumIncl (fun b => barT (Q.left b) n b) b) hrot).trans
          (rawLayerMap_incl φ n b (rawRotate P n a b (f ⊗ₜ y))).symm)).trans
        ((map_neg (rawLayerMap φ n) _).symm.trans
          (congrArg (rawLayerMap φ n) (rawCyclic_gen P n a b f y).symm)))
  rw [hgen]
  change rawNoncyclic Q n _ + rawCyclic Q n _ =
    rawLayerMap φ n (rawNoncyclic P n _ + rawCyclic P n _)
  rw [map_add, hnon, hcyc]

theorem rawMap_incl (φ : Bimodule.Hom P Q) (n : ℕ) (x : RawLayer P n) :
    rawMap φ (GComplex.sumIncl (rawLayerComplex P) n x) =
      GComplex.sumIncl (rawLayerComplex Q) n (rawLayerMap φ n x) := by
  have h₁ : GComplex.sumIncl (rawLayerComplex P) n x =
      DirectSum.lof k ℕ (fun m => (rawLayerComplex P m).V) n x :=
    lof_dec_irrel _ instDecidableEqNat n x
  have h₂ : GComplex.sumIncl (rawLayerComplex Q) n (rawLayerMap φ n x) =
      DirectSum.lof k ℕ (fun m => (rawLayerComplex Q m).V) n (rawLayerMap φ n x) :=
    lof_dec_irrel _ instDecidableEqNat n (rawLayerMap φ n x)
  exact (congrArg (rawMap φ) h₁).trans
    ((DirectSum.lmap_lof (fun m => rawLayerMap φ m) n x).trans h₂.symm)

/-- Strict bimodule maps induce chain maps on `rawComplex`. -/
def rawMapHom (φ : Bimodule.Hom P Q) : GComplex.Hom (rawComplex P) (rawComplex Q) where
  f := rawMap φ
  comm := by
    refine GComplex.sum_ext fun n x => ?_
    rcases n with _ | n
    · change rawMap φ ((rawInternalComplex P).d (GComplex.sumIncl _ 0 x) +
          rawBoundary P (GComplex.sumIncl _ 0 x)) =
        (rawInternalComplex Q).d (rawMap φ (GComplex.sumIncl _ 0 x)) +
          rawBoundary Q (rawMap φ (GComplex.sumIncl _ 0 x))
      rw [GComplex.sum_d_incl, rawBoundary_incl_zero, add_zero, rawMap_incl, rawMap_incl,
        GComplex.sum_d_incl, rawBoundary_incl_zero, add_zero, rawLayerMap_d]
    · change rawMap φ ((rawInternalComplex P).d (GComplex.sumIncl _ (n + 1) x) +
          rawBoundary P (GComplex.sumIncl _ (n + 1) x)) =
        (rawInternalComplex Q).d (rawMap φ (GComplex.sumIncl _ (n + 1) x)) +
          rawBoundary Q (rawMap φ (GComplex.sumIncl _ (n + 1) x))
      have hb := LinearMap.congr_fun (rawLayerMap_boundary φ n) x
      simp only [LinearMap.comp_apply] at hb
      rw [map_add, GComplex.sum_d_incl, rawBoundary_incl_succ, rawMap_incl, rawMap_incl,
        rawMap_incl, GComplex.sum_d_incl, rawBoundary_incl_succ, rawLayerMap_d, hb]
  deg_le h q := GComplex.sum_deg_le
    (S := ((rawComplex Q).deg h q).comap (rawMap φ))
    fun n x hx => by
      change rawMap φ (GComplex.sumIncl (rawLayerComplex P) n x) ∈
        (rawInternalComplex Q).deg h q
      rw [rawMap_incl]
      exact GComplex.sumIncl_mem (rawLayerComplex Q) n (rawLayerMap_mem φ n hx)

/-- Strict bimodule maps induce bigraded chain maps on the normalized trace `complex`. -/
def mapHom (φ : Bimodule.Hom P Q) : GComplex.Hom (complex P) (complex Q) where
  f := map φ
  comm := by
    refine LinearMap.ext ((normalize_surjective P).forall.2 fun z => ?_)
    have h₁ : normalize Q (rawMap φ ((rawComplex P).d z)) =
        map φ (normalize P ((rawComplex P).d z)) :=
      LinearMap.congr_fun (normalize_rawMap φ) ((rawComplex P).d z)
    have h₂ : rawMap φ ((rawComplex P).d z) = (rawComplex Q).d (rawMap φ z) :=
      (rawMapHom φ).comm_apply z
    have h₃ : normalize Q ((rawComplex Q).d (rawMap φ z)) =
        (complex Q).d (normalize Q (rawMap φ z)) :=
      (normalizeChainHom Q).comm_apply (rawMap φ z)
    have h₄ : normalize P ((rawComplex P).d z) = (complex P).d (normalize P z) :=
      (normalizeChainHom P).comm_apply z
    have h₅ : normalize Q (rawMap φ z) = map φ (normalize P z) :=
      LinearMap.congr_fun (normalize_rawMap φ) z
    exact (congrArg (map φ) h₄.symm).trans
      (h₁.symm.trans ((congrArg (normalize Q) h₂).trans (h₃.trans (congrArg (complex Q).d h₅))))
  deg_le h q x hx := by
    rcases (normalizeInternalHom P).surjective_deg (normalizeInternalHom_surjective P) hx with
      ⟨z, hz, rfl⟩
    have h₅ : normalize Q (rawMap φ z) = map φ ((normalizeInternalHom P).f z) :=
      LinearMap.congr_fun (normalize_rawMap φ) z
    change map φ ((normalizeInternalHom P).f z) ∈ (complex Q).deg h q
    rw [← h₅]
    exact (normalizeChainHom Q).deg_le h q ((rawMapHom φ).deg_le h q hz)

@[simp] theorem mapHom_id : mapHom (Bimodule.Hom.id P) = GComplex.Hom.id (complex P) :=
  GComplex.Hom.ext (show (mapHom (Bimodule.Hom.id P)).f = (GComplex.Hom.id (complex P)).f from
    map_id P)

@[simp] theorem mapHom_comp (ψ : Bimodule.Hom Q R) (φ : Bimodule.Hom P Q) :
    mapHom (ψ.comp φ) = (mapHom ψ).comp (mapHom φ) :=
  GComplex.Hom.ext (show (mapHom (ψ.comp φ)).f = ((mapHom ψ).comp (mapHom φ)).f from
    map_comp ψ φ)

end Functoriality

/-! ### Length-zero inclusion, cyclic balance, and universal balanced evaluations -/

theorem insertZero_eq_sumIncl (a : C.Obj) (x : (P.obj a a).V) :
    insertZero P a x =
      GComplex.sumIncl (layerComplex P) 0
        (GComplex.sumIncl (fun b => normalizedTail P b 0 b) a x) := by
  classical
  exact lof_dec_irrel (N := fun n => (layerComplex P n).V) _ _ 0
    (GComplex.sumIncl (fun b => normalizedTail P b 0 b) a x)

/-- Including a length-zero diagonal coefficient preserves bidegree. -/
theorem insertZero_mem (a : C.Obj) {h q : ℤ} {x : (P.obj a a).V}
    (hx : x ∈ (P.obj a a).deg h q) :
    insertZero P a x ∈ (complex P).deg h q := by
  have hx' : x ∈ (normalizedTail P a 0 a).deg h q := by
    rwa [normalizedTail_degree_zero]
  rw [insertZero_eq_sumIncl]
  exact GComplex.sumIncl_mem (layerComplex P) 0
    (GComplex.sumIncl_mem (fun b => normalizedTail P b 0 b) a hx')

/-- At bar length zero, the total Hochschild differential is the coefficient differential. -/
theorem complex_d_insertZero (a : C.Obj) (x : (P.obj a a).V) :
    (complex P).d (insertZero P a x) = insertZero P a ((P.obj a a).d x) := by
  classical
  let z₀ : RawChains P :=
    GComplex.sumIncl (rawLayerComplex P) 0 (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a x)
  have hnorm : normalize P z₀ = insertZero P a x :=
    (normalize_incl P 0 _).trans
      ((congrArg (GComplex.sumIncl (layerComplex P) 0) (normalizeLayer_incl P 0 a x)).trans
        (insertZero_eq_sumIncl P a x).symm)
  have hd : normalize P ((rawComplex P).d z₀) = insertZero P a ((P.obj a a).d x) := by
    have hdz : (rawComplex P).d z₀ =
        GComplex.sumIncl (rawLayerComplex P) 0
          (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a ((P.obj a a).d x)) :=
      ((congrArg ((rawInternalComplex P).d z₀ + ·) (rawBoundary_incl_zero P _)).trans
        (add_zero ((rawInternalComplex P).d z₀))).trans
        ((GComplex.sum_d_incl (rawLayerComplex P) 0 _).trans
          (congrArg (GComplex.sumIncl (rawLayerComplex P) 0)
            (GComplex.sum_d_incl (fun b => barT (P.left b) 0 b) a x)))
    exact (congrArg (normalize P) hdz).trans
      ((normalize_incl P 0 _).trans
        ((congrArg (GComplex.sumIncl (layerComplex P) 0)
          (normalizeLayer_incl P 0 a ((P.obj a a).d x))).trans
          (insertZero_eq_sumIncl P a ((P.obj a a).d x)).symm))
  exact (congrArg (complex P).d hnorm.symm).trans
    (((normalizeChainHom P).comm_apply z₀).symm.trans hd)

/-- Length-zero coefficient inclusion as a chain map `(P.obj a a) → complex P`. -/
def insertZeroHom (a : C.Obj) : GComplex.Hom (P.obj a a) (complex P) where
  f := insertZero P a
  comm := LinearMap.ext fun x => (complex_d_insertZero P a x).symm
  deg_le _ _ _ hx := insertZero_mem P a hx

open Classical in
/-- A length-one normalized cyclic generator `[sf | x]` at base `a`. -/
def insertOne (a b : C.Obj) (f : (C.Hom b a).V) (x : (P.obj a b).V) : Chains P :=
  GComplex.sumIncl (layerComplex P) 1
    (DirectSum.lof k C.Obj (fun d => Tail P d 1 d) a (prepend P a 0 b a f x))

/-- The cyclic Hochschild boundary of `[sf | x]` is `f • x - (-1)^{|f||x|} x • f`. -/
theorem boundary_insertOne (a b : C.Obj) {h₁ q₁ h₂ q₂ : ℤ}
    {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hf : f ∈ (C.Hom b a).deg h₁ q₁) (hx : x ∈ (P.obj a b).deg h₂ q₂) :
    boundary P (insertOne P a b f x) =
      insertZero P a ((P.left a).actL b a f x) -
        (Int.negOnePow (h₁ * h₂) : ℤ) • insertZero P b ((P.right b).actR b a x f) := by
  classical
  have hnorm : normalize P (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f x)) =
      insertOne P a b f x :=
    (normalize_incl P 1 _).trans
      (congrArg (GComplex.sumIncl (layerComplex P) 1) (normalizeLayer_rawGen P 0 a b f x))
  have hnon : normalizeLayer P 0 (rawNoncyclic P 0 (rawGen P 0 a b f x)) =
      GComplex.sumIncl (fun d => normalizedTail P d 0 d) a ((P.left a).actL b a f x) :=
    (congrArg (normalizeLayer P 0)
      ((rawNoncyclic_gen P 0 a b f x).trans
        (congrArg (GComplex.sumIncl (fun d => barT (P.left d) 0 d) a)
          (barFaceZero_gen (P.left a) a b f x)))).trans
      (normalizeLayer_incl P 0 a _)
  have hcyc : normalizeLayer P 0 (rawCyclic P 0 (rawGen P 0 a b f x)) =
      -((Int.negOnePow (h₁ * h₂) : ℤ) •
        GComplex.sumIncl (fun d => normalizedTail P d 0 d) b ((P.right b).actR b a x f)) :=
    (congrArg (normalizeLayer P 0)
      ((rawCyclic_gen P 0 a b f x).trans
        (congrArg Neg.neg (congrArg (GComplex.sumIncl (fun d => barT (P.left d) 0 d) b)
          (rawRotate_tmul P 0 a b hf (show x ∈ (barT (P.left a) 0 b).deg h₂ q₂ from hx)))))).trans
      ((map_neg (normalizeLayer P 0) _).trans
        (congrArg Neg.neg
          ((normalizeLayer_incl P 0 b _).trans
            (map_zsmul (DirectSum.lof k C.Obj (fun d => Tail P d 0 d) b) _ _))))
  calc
    boundary P (insertOne P a b f x)
      = normalize P (rawBoundary P (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f x))) :=
        (congrArg (boundary P) hnorm.symm).trans (boundary_normalize_apply P _)
    _ = GComplex.sumIncl (layerComplex P) 0
          (normalizeLayer P 0 (rawNoncyclic P 0 (rawGen P 0 a b f x)) +
            normalizeLayer P 0 (rawCyclic P 0 (rawGen P 0 a b f x))) :=
        (congrArg (normalize P) (rawBoundary_incl_succ P 0 _)).trans
          ((normalize_incl P 0 _).trans
            (congrArg (GComplex.sumIncl (layerComplex P) 0) (map_add (normalizeLayer P 0) _ _)))
    _ = insertZero P a ((P.left a).actL b a f x) -
          (Int.negOnePow (h₁ * h₂) : ℤ) • insertZero P b ((P.right b).actR b a x f) := by
        rw [hnon, hcyc, map_add, map_neg, map_zsmul,
          ← insertZero_eq_sumIncl, ← insertZero_eq_sumIncl, sub_eq_add_neg]

/-- Total differential of a length-one generator `[sf | x]`. -/
theorem complex_d_insertOne (a b : C.Obj) {h₁ q₁ h₂ q₂ : ℤ}
    {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hf : f ∈ (C.Hom b a).deg h₁ q₁) (hx : x ∈ (P.obj a b).deg h₂ q₂) :
    (complex P).d (insertOne P a b f x) =
      -insertOne P a b ((C.Hom b a).d f) x -
        insertOne P a b ((C.Hom b a).sgn f) ((P.obj a b).d x) +
        (insertZero P a ((P.left a).actL b a f x) -
          (Int.negOnePow (h₁ * h₂) : ℤ) • insertZero P b ((P.right b).actR b a x f)) := by
  classical
  have hnorm : normalize P (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f x)) =
      insertOne P a b f x :=
    (normalize_incl P 1 _).trans
      (congrArg (GComplex.sumIncl (layerComplex P) 1) (normalizeLayer_rawGen P 0 a b f x))
  have hint : internalD P (insertOne P a b f x) =
      -insertOne P a b ((C.Hom b a).d f) x -
        insertOne P a b ((C.Hom b a).sgn f) ((P.obj a b).d x) := by
    refine (congrArg (internalD P) hnorm.symm).trans ?_
    refine (normalize_rawInternalD P _).symm.trans ?_
    refine (congrArg (normalize P)
      ((GComplex.sum_d_incl (rawLayerComplex P) 1 _).trans
        (congrArg (GComplex.sumIncl (rawLayerComplex P) 1) (rawGen_d P 0 a b f x)))).trans ?_
    rw [map_sub, map_neg, map_sub, map_neg, normalize_incl, normalize_incl,
      normalizeLayer_rawGen, normalizeLayer_rawGen]
    rfl
  change internalD P (insertOne P a b f x) + boundary P (insertOne P a b f x) = _
  rw [hint, boundary_insertOne P a b hf hx]

theorem d_actL_closed (a b : C.Obj) {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hdf : (C.Hom b a).d f = 0) (hdx : (P.obj a b).d x = 0) :
    (complex P).d (insertZero P a ((P.left a).actL b a f x)) = 0 := by
  refine (complex_d_insertZero P a _).trans ?_
  have hd : (P.obj a a).d ((P.left a).actL b a f x) = 0 :=
    ((P.left a).d_actL b a f x).trans
      ((congrArg₂ (· + ·)
        ((congrArg (fun u => (P.left a).actL b a u x) hdf).trans
          (LinearMap.congr_fun (map_zero ((P.left a).actL b a)) x))
        ((congrArg ((P.left a).actL b a ((C.Hom b a).sgn f)) hdx).trans (map_zero _))).trans
        (add_zero 0))
  exact (congrArg (insertZero P a) hd).trans (map_zero _)

theorem d_actR_closed (a b : C.Obj) {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hdf : (C.Hom b a).d f = 0) (hdx : (P.obj a b).d x = 0) :
    (complex P).d (insertZero P b ((P.right b).actR b a x f)) = 0 := by
  refine (complex_d_insertZero P b _).trans ?_
  have hd : (P.obj b b).d ((P.right b).actR b a x f) = 0 :=
    ((P.right b).d_actR b a x f).trans
      ((congrArg₂ (· + ·)
        ((congrArg (fun u => (P.right b).actR b a u f) hdx).trans
          (LinearMap.congr_fun (map_zero ((P.right b).actR b a)) f))
        ((congrArg ((P.right b).actR b a ((P.obj a b).sgn x)) hdf).trans (map_zero _))).trans
        (add_zero 0))
  exact (congrArg (insertZero P b) hd).trans (map_zero _)

/-- The differential on a length-one generator with closed letters is its signed
cyclic commutator (F l.254–266). -/
theorem complex_d_insertOne_of_closed (a b : C.Obj) {h₁ q₁ h₂ q₂ : ℤ}
    {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hf : f ∈ (C.Hom b a).deg h₁ q₁) (hx : x ∈ (P.obj a b).deg h₂ q₂)
    (hdf : (C.Hom b a).d f = 0) (hdx : (P.obj a b).d x = 0) :
    (complex P).d (insertOne P a b f x) =
      insertZero P a ((P.left a).actL b a f x) -
        (Int.negOnePow (h₁ * h₂) : ℤ) • insertZero P b ((P.right b).actR b a x f) := by
  have hzero_f : insertOne P a b (0 : (C.Hom b a).V) x = 0 := by
    classical
    simp only [insertOne, prepend, map_zero, zero_tmul]
  have hzero_x : insertOne P a b ((C.Hom b a).sgn f) (0 : (P.obj a b).V) = 0 := by
    classical
    simp only [insertOne, prepend, tmul_zero, map_zero]
  rw [complex_d_insertOne P a b hf hx, hdf, hdx, hzero_f, hzero_x, neg_zero, sub_zero, zero_add]

/-- Cyclic balance in Hochschild cohomology (F l.254-266, 2564-2576): for closed homogeneous
`f : b → a` and `x ∈ P(a, b)`, `[f • x] = (-1)^{|f||x|} [x • f]` in `(complex P).H`. -/
theorem cls_actL_eq_cls_actR (a b : C.Obj) {h₁ q₁ h₂ q₂ : ℤ}
    {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hf : f ∈ (C.Hom b a).deg h₁ q₁) (hx : x ∈ (P.obj a b).deg h₂ q₂)
    (hdf : (C.Hom b a).d f = 0) (hdx : (P.obj a b).d x = 0) :
    (complex P).cls (insertZero P a ((P.left a).actL b a f x)) (d_actL_closed P a b hdf hdx) =
    (Int.negOnePow (h₁ * h₂) : ℤ) •
      (complex P).cls (insertZero P b ((P.right b).actR b a x f))
        (d_actR_closed P a b hdf hdx) := by
  let q := Submodule.mkQ ((complex P).coboundaries.comap (complex P).cocycles.subtype)
  change q _ = (Int.negOnePow (h₁ * h₂) : ℤ) • q _
  rw [← map_zsmul q, ← sub_eq_zero, ← map_sub q]
  exact (Submodule.Quotient.mk_eq_zero _).2
    ⟨insertOne P a b f x, complex_d_insertOne_of_closed P a b hf hx hdf hdx⟩

/-- A strict dg cyclic evaluation on diagonal coefficients `P(a, a) → V` (F l.2591-2595). -/
structure BalancedEval (P : Bimodule C C) (V : GComplex k) where
  /-- Component chain maps on diagonal values. -/
  app : ∀ a, GComplex.Hom (P.obj a a) V
  /-- Signed cyclic balance for all homogeneous arrows and coefficients. -/
  balance : ∀ a b {h₁ q₁ h₂ q₂ : ℤ} {f : (C.Hom b a).V} {x : (P.obj a b).V},
    f ∈ (C.Hom b a).deg h₁ q₁ → x ∈ (P.obj a b).deg h₂ q₂ →
      (app a).f ((P.left a).actL b a f x) =
        (Int.negOnePow (h₁ * h₂) : ℤ) • (app b).f ((P.right b).actR b a x f)

namespace BalancedEval

variable {P} {V : GComplex k} (E : BalancedEval P V)

open Classical in
/-- Extend a strictly balanced evaluation by zero on positive bar lengths. -/
def evalLinear : Chains P →ₗ[k] V.V :=
  DirectSum.toModule k ℕ V.V fun n => match n with
    | 0 => DirectSum.toModule k C.Obj V.V fun a => (E.app a).f
    | _ + 1 => 0

open Classical in
theorem evalLinear_incl_zero (x : Layer P 0) :
    E.evalLinear (GComplex.sumIncl (layerComplex P) 0 x) =
      DirectSum.toModule k C.Obj V.V (fun a => (E.app a).f) x :=
  (congrArg E.evalLinear
    (lof_dec_irrel _ instDecidableEqNat 0 x)).trans (DirectSum.toModule_lof k 0 x)

theorem evalLinear_incl_succ (n : ℕ) (x : Layer P (n + 1)) :
    E.evalLinear (GComplex.sumIncl (layerComplex P) (n + 1) x) = 0 :=
  (congrArg E.evalLinear
    (lof_dec_irrel _ instDecidableEqNat (n + 1) x)).trans (DirectSum.toModule_lof k (n + 1) x)

@[simp] theorem evalLinear_insertZero (a : C.Obj) (x : (P.obj a a).V) :
    E.evalLinear (insertZero P a x) = (E.app a).f x := by
  classical
  have h₀ : E.evalLinear (insertZero P a x) =
      DirectSum.toModule k C.Obj V.V (fun b => (E.app b).f)
        (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a x) :=
    (congrArg E.evalLinear (insertZero_eq_sumIncl P a x)).trans
      (E.evalLinear_incl_zero (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a x))
  exact h₀.trans (DirectSum.toModule_lof k (M := fun b => Tail P b 0 b) a x)

/-- A strictly balanced dg evaluation induces a canonical chain map out of `Trace.complex P`. -/
def chainMap : GComplex.Hom (complex P) V where
  f := E.evalLinear
  comm := by
    refine LinearMap.ext ((normalize_surjective P).forall.2 fun z => ?_)
    suffices hraw : E.evalLinear ∘ₗ normalize P ∘ₗ (rawComplex P).d =
        V.d ∘ₗ E.evalLinear ∘ₗ normalize P by
      have hz : E.evalLinear (normalize P ((rawComplex P).d z)) =
          V.d (E.evalLinear (normalize P z)) := LinearMap.congr_fun hraw z
      exact (congrArg E.evalLinear ((normalizeChainHom P).comm_apply z).symm).trans hz
    refine GComplex.sum_ext fun n x => ?_
    rcases n with _ | _ | n
    · have h0 : E.evalLinear ∘ₗ normalize P ∘ₗ (rawComplex P).d ∘ₗ
          GComplex.sumIncl (rawLayerComplex P) 0 =
          V.d ∘ₗ E.evalLinear ∘ₗ normalize P ∘ₗ GComplex.sumIncl (rawLayerComplex P) 0 := by
        refine GComplex.sum_ext fun a y => ?_
        let zay : RawChains P :=
          GComplex.sumIncl (rawLayerComplex P) 0
            (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a y)
        have hdz : (rawComplex P).d zay =
            GComplex.sumIncl (rawLayerComplex P) 0
              (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a ((P.obj a a).d y)) :=
          ((congrArg ((rawInternalComplex P).d zay + ·) (rawBoundary_incl_zero P _)).trans
            (add_zero ((rawInternalComplex P).d zay))).trans
            ((GComplex.sum_d_incl (rawLayerComplex P) 0 _).trans
              (congrArg (GComplex.sumIncl (rawLayerComplex P) 0)
                (GComplex.sum_d_incl (fun b => barT (P.left b) 0 b) a y)))
        have hn₁ : normalize P (GComplex.sumIncl (rawLayerComplex P) 0
            (GComplex.sumIncl (fun b => barT (P.left b) 0 b) a ((P.obj a a).d y))) =
            insertZero P a ((P.obj a a).d y) :=
          (normalize_incl P 0 _).trans
            ((congrArg (GComplex.sumIncl (layerComplex P) 0)
              (normalizeLayer_incl P 0 a ((P.obj a a).d y))).trans
              (insertZero_eq_sumIncl P a ((P.obj a a).d y)).symm)
        have hn₂ : normalize P zay = insertZero P a y :=
          (normalize_incl P 0 _).trans
            ((congrArg (GComplex.sumIncl (layerComplex P) 0) (normalizeLayer_incl P 0 a y)).trans
              (insertZero_eq_sumIncl P a y).symm)
        exact (congrArg E.evalLinear ((congrArg (normalize P) hdz).trans hn₁)).trans
          ((E.evalLinear_insertZero a _).trans
            (((E.app a).comm_apply y).trans
              (congrArg V.d ((congrArg E.evalLinear hn₂).trans
                (E.evalLinear_insertZero a y)).symm)))
      exact LinearMap.congr_fun h0 x
    · have h1 : E.evalLinear ∘ₗ normalize P ∘ₗ (rawComplex P).d ∘ₗ
          GComplex.sumIncl (rawLayerComplex P) 1 =
          V.d ∘ₗ E.evalLinear ∘ₗ normalize P ∘ₗ GComplex.sumIncl (rawLayerComplex P) 1 := by
        refine (rawLayerComplex P 1).hom_ext fun h q _ hx => ?_
        refine (GComplex.sum_deg_le
          (S := LinearMap.eqLocus _ _) fun a u hu => ?_) hx
        refine (barStep_deg_le
          (S := (LinearMap.eqLocus _ _).comap
            (GComplex.sumIncl (fun a => barT (P.left a) 1 a) a))
          fun b h₁ q₁ f y hf hy => ?_) hu
        have h_int : E.evalLinear (normalize P ((rawInternalComplex P).d
            (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f y)))) = 0 :=
          (congrArg E.evalLinear
            ((congrArg (normalize P) (GComplex.sum_d_incl (rawLayerComplex P) 1 _)).trans
              (normalize_incl P 1 _))).trans (E.evalLinear_incl_succ 0 _)
        have h_rhs : V.d (E.evalLinear (normalize P
            (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f y)))) = 0 :=
          (congrArg V.d ((congrArg E.evalLinear (normalize_incl P 1 _)).trans
            (E.evalLinear_incl_succ 0 _))).trans (map_zero V.d)
        have h_bd : E.evalLinear (normalize P (rawBoundary P
            (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f y)))) = 0 := by
          have hn : normalize P (GComplex.sumIncl (rawLayerComplex P) 1 (rawGen P 0 a b f y)) =
              insertOne P a b f y :=
            (normalize_incl P 1 _).trans
              (congrArg (GComplex.sumIncl (layerComplex P) 1) (normalizeLayer_rawGen P 0 a b f y))
          refine (congrArg E.evalLinear
            ((boundary_normalize_apply P _).symm.trans
              ((congrArg (boundary P) hn).trans (boundary_insertOne P a b hf hy)))).trans ?_
          rw [map_sub, map_zsmul, E.evalLinear_insertZero, E.evalLinear_insertZero,
            E.balance a b hf hy, sub_self]
        exact ((map_add (E.evalLinear ∘ₗ normalize P) _ _).trans
          (congrArg₂ (· + ·) h_int h_bd)).trans ((add_zero 0).trans h_rhs.symm)
      exact LinearMap.congr_fun h1 x
    · have h_int : E.evalLinear (normalize P ((rawInternalComplex P).d
          (GComplex.sumIncl (rawLayerComplex P) (n + 2) x))) = 0 :=
        (congrArg E.evalLinear
          ((congrArg (normalize P) (GComplex.sum_d_incl (rawLayerComplex P) (n + 2) x)).trans
            (normalize_incl P (n + 2) _))).trans (E.evalLinear_incl_succ (n + 1) _)
      have h_bd : E.evalLinear (normalize P (rawBoundary P
          (GComplex.sumIncl (rawLayerComplex P) (n + 2) x))) = 0 :=
        (congrArg E.evalLinear
          ((congrArg (normalize P) (rawBoundary_incl_succ P (n + 1) x)).trans
            (normalize_incl P (n + 1) _))).trans (E.evalLinear_incl_succ n _)
      have h_rhs : V.d (E.evalLinear (normalize P
          (GComplex.sumIncl (rawLayerComplex P) (n + 2) x))) = 0 :=
        (congrArg V.d ((congrArg E.evalLinear (normalize_incl P (n + 2) x)).trans
          (E.evalLinear_incl_succ (n + 1) _))).trans (map_zero V.d)
      exact ((map_add (E.evalLinear ∘ₗ normalize P) _ _).trans
        (congrArg₂ (· + ·) h_int h_bd)).trans ((add_zero 0).trans h_rhs.symm)
  deg_le h q x hx := by
    classical
    rcases (normalizeInternalHom P).surjective_deg (normalizeInternalHom_surjective P) hx with
      ⟨z, hz, rfl⟩
    refine (GComplex.sum_deg_le (A := rawLayerComplex P)
      (S := (V.deg h q).comap (E.evalLinear ∘ₗ normalize P))
      fun n y hy => ?_) hz
    change E.evalLinear (normalize P (GComplex.sumIncl (rawLayerComplex P) n y)) ∈ V.deg h q
    rw [normalize_incl]
    rcases n with _ | n
    · refine (GComplex.sum_deg_le (A := fun a => barT (P.left a) 0 a)
        (S := (V.deg h q).comap (E.evalLinear ∘ₗ GComplex.sumIncl (layerComplex P) 0 ∘ₗ
          normalizeLayer P 0))
        fun a w hw => ?_) hy
      change E.evalLinear (GComplex.sumIncl (layerComplex P) 0
        (normalizeLayer P 0 (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a w))) ∈ V.deg h q
      have heval : E.evalLinear (GComplex.sumIncl (layerComplex P) 0
          (normalizeLayer P 0 (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a w))) =
          (E.app a).f w :=
        (congrArg E.evalLinear
          ((congrArg (GComplex.sumIncl (layerComplex P) 0) (normalizeLayer_incl P 0 a w)).trans
            (insertZero_eq_sumIncl P a w).symm)).trans (E.evalLinear_insertZero a w)
      rw [heval]
      exact (E.app a).deg_le h q hw
    · rw [E.evalLinear_incl_succ]
      exact zero_mem _

end BalancedEval

end ExoticS4.Strict.Trace
