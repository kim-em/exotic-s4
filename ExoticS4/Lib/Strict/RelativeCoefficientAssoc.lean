/-
Associativity of relative gluing coefficient maps.
Route S K.9; F l.562–576.
-/
module

public import ExoticS4.Lib.Strict.RelativeUnit

/-!
# Associativity of the relative gluing coefficients

The strict module laws identify the two iterated whiskering operations.
The two parenthesizations give the same Koszul sign.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- A dg functor maps an object transport to the transport of its image. -/
private theorem DGFunctor.map_castHom (F : DGFunctor C D) {x y x' y' : C.Obj} (hx : x = x')
    (hy : y = y') (f : (C.Hom x y).V) :
    (F.map x' y').f ((C.castHom hx hy).f f) =
      (D.castHom (congrArg F.obj hx) (congrArg F.obj hy)).f ((F.map x y).f f) := by
  cases hx
  cases hy
  rfl

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat
open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

private def RightFamily.composeRaw {p q r : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (z : (R.Cat r).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj)
    (m : ((R.homModule x y).obj a).V) (n : ((R.homModule y z).obj b).V) :
    ((R.homModule x z).obj (A.mulObj a b)).V :=
  ((R.Cat r).castHom (R.act_assoc x a b) (rfl : z = z)).f
    ((R.Cat r).compL _ _ z n ((R.act q r).onTensor m ((A.Cat q r).id b)))

private theorem RightFamily.composeRaw_assoc {p q r s : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (z : (R.Cat r).Obj) (w : (R.Cat s).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj) (c : (A.Cat r s).Obj)
    (m : ((R.homModule x y).obj a).V) (n : ((R.homModule y z).obj b).V)
    (t : ((R.homModule z w).obj c).V) :
    (R.castCoefficient x w (A.mul_assoc a b c)).f
        (R.composeRaw x z w (A.mulObj a b) c (R.composeRaw x y z a b m n) t) =
      R.composeRaw x y w a (A.mulObj b c) m (R.composeRaw y z w b c n t) := by
  let H := (R.act q r).compFunctor (inrFunctor (R.Cat q) (A.Cat q r) b)
  let F := (R.act r s).compFunctor (inrFunctor (R.Cat r) (A.Cat r s) c)
  let G := (R.act q s).compFunctor (inrFunctor (R.Cat q) (A.Cat q s) (A.mulObj b c))
  let E := R.Cat s
  let u := (R.act p q).obj (x, a)
  let u₁ := H.obj u
  let u₂ := (R.act p r).obj (x, A.mulObj a b)
  let ue : u₁ = u₂ := R.act_assoc x a b
  let v := H.obj y
  let eu : F.obj u₁ = G.obj u := R.act_assoc u b c
  let ey : F.obj v = G.obj y := R.act_assoc y b c
  let ew : G.obj u = (R.act p s).obj (x, A.mulObj a (A.mulObj b c)) :=
    R.act_assoc x a (A.mulObj b c)
  let eA : F.obj u₂ = (R.act p s).obj (x, A.mulObj (A.mulObj a b) c) :=
    R.act_assoc x (A.mulObj a b) c
  let eB := congrArg (fun a' => (R.act p s).obj (x, a')) (A.mul_assoc a b c)
  let m₁ := (H.map u y).f m
  let m₂ := (F.map u₁ v).f m₁
  let n₂ := (F.map v z).f n
  have hm : (E.castHom eu ey).f m₂ = (G.map u y).f m := by
    have h := R.act_assoc_hom u y b b c c m ((A.Cat q r).id b) ((A.Cat r s).id c)
    have hId : ((A.hcomp q r s).map (b, c) (b, c)).f
        ((A.Cat q r).id b ⊗ₜ[k] (A.Cat r s).id c) = (A.Cat q s).id (A.mulObj b c) :=
      (A.hcomp q r s).map_id (b, c)
    refine h.trans ?_
    exact congrArg (fun i => (R.act q s).onTensor m i) hId
  have hF : (F.map u₂ z).f (((R.Cat r).castHom ue (rfl : z = z)).f
        ((R.Cat r).compL u₁ v z n m₁)) =
      (E.castHom (congrArg F.obj ue) (rfl : F.obj z = F.obj z)).f (E.compL (F.obj u₁) (F.obj v)
        (F.obj z) n₂ m₂) :=
    (F.map_castHom ue (rfl : z = z) _).trans
      (congrArg (E.castHom (congrArg F.obj ue) (rfl : F.obj z = F.obj z)).f
        (F.map_comp u₁ v z m₁ n))
  let lhsE := ((congrArg F.obj ue).trans eA).trans eB
  let rhsE := eu.trans ew
  have hl :
      (R.castCoefficient x w (A.mul_assoc a b c)).f
          (R.composeRaw x z w (A.mulObj a b) c (R.composeRaw x y z a b m n) t) =
        (E.castHom lhsE (rfl : w = w)).f
          (E.compL (F.obj u₁) (F.obj z) w t (E.compL (F.obj u₁) (F.obj v) (F.obj z) n₂ m₂)) := by
    change (E.castHom eB (rfl : w = w)).f ((E.castHom eA (rfl : w = w)).f
      (E.compL (F.obj u₂) (F.obj z) w t ((F.map u₂ z).f
        (((R.Cat r).castHom ue (rfl : z = z)).f ((R.Cat r).compL u₁ v z n m₁))))) = _
    refine (congrArg (fun j => (E.castHom eB (rfl : w = w)).f ((E.castHom eA (rfl : w = w)).f
      (E.compL (F.obj u₂) (F.obj z) w t j))) hF).trans ?_
    refine (congrArg (fun j => (E.castHom eB (rfl : w = w)).f
      ((E.castHom eA (rfl : w = w)).f j)) (E.castHom_comp_f (congrArg F.obj ue)
        (rfl : F.obj z = F.obj z) (rfl : w = w) t
        (E.compL (F.obj u₁) (F.obj v) (F.obj z) n₂ m₂)).symm).trans ?_
    let j := E.compL (F.obj u₁) (F.obj z) w t (E.compL (F.obj u₁) (F.obj v) (F.obj z) n₂ m₂)
    refine (congrArg (E.castHom eB (rfl : w = w)).f
      (LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp (congrArg F.obj ue) eA
        (rfl : w = w) (rfl : w = w))) j)).trans ?_
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp
      ((congrArg F.obj ue).trans eA) eB (rfl : w = w) (rfl : w = w))) j
  have hr :
      R.composeRaw x y w a (A.mulObj b c) m (R.composeRaw y z w b c n t) =
        (E.castHom rhsE (rfl : w = w)).f
          (E.compL (F.obj u₁) (F.obj v) w (E.compL (F.obj v) (F.obj z) w t n₂) m₂) := by
    change (E.castHom ew (rfl : w = w)).f
      (E.compL (G.obj u) (G.obj y) w ((E.castHom ey (rfl : w = w)).f
        (E.compL (F.obj v) (F.obj z) w t n₂)) ((G.map u y).f m)) = _
    refine (congrArg (fun j => (E.castHom ew (rfl : w = w)).f
      (E.compL (G.obj u) (G.obj y) w ((E.castHom ey (rfl : w = w)).f
        (E.compL (F.obj v) (F.obj z) w t n₂)) j)) hm.symm).trans ?_
    refine (congrArg (E.castHom ew (rfl : w = w)).f
      (E.castHom_comp_f eu ey (rfl : w = w) (E.compL (F.obj v) (F.obj z) w t n₂) m₂).symm).trans ?_
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp eu ew
      (rfl : w = w) (rfl : w = w))) _
  exact hl.trans ((congrArg (E.castHom lhsE (rfl : w = w)).f
    (E.assoc (F.obj u₁) (F.obj v) (F.obj z) w m₂ n₂ t).symm).trans hr.symm)

private def LeftFamily.composeRaw {p q r : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (z : (L.Cat r).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj)
    (m : ((L.homModule x y).obj a).V) (n : ((L.homModule y z).obj b).V) :
    ((L.homModule x z).obj (A.mulObj a b)).V :=
  ((L.Cat p).castHom (rfl : x = x) (L.act_assoc a b z)).f
    ((L.Cat p).compL x _ _ ((L.act p q).onTensor ((A.Cat p q).id a) n) m)

private theorem LeftFamily.composeRaw_assoc {p q r s : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (z : (L.Cat r).Obj) (w : (L.Cat s).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj) (c : (A.Cat r s).Obj)
    (m : ((L.homModule x y).obj a).V) (n : ((L.homModule y z).obj b).V)
    (t : ((L.homModule z w).obj c).V) :
    (L.castCoefficient x w (A.mul_assoc a b c)).f
        (L.composeRaw x z w (A.mulObj a b) c (L.composeRaw x y z a b m n) t) =
      L.composeRaw x y w a (A.mulObj b c) m (L.composeRaw y z w b c n t) := by
  let F := (L.act p q).compFunctor (inlFunctor (A.Cat p q) (L.Cat q) a)
  let H := (L.act q r).compFunctor (inlFunctor (A.Cat q r) (L.Cat r) b)
  let G := (L.act p r).compFunctor (inlFunctor (A.Cat p r) (L.Cat r) (A.mulObj a b))
  let E := L.Cat p
  let u := (L.act r s).obj (c, w)
  let u₁ := H.obj u
  let u₂ := (L.act q s).obj (A.mulObj b c, w)
  let ue : u₁ = u₂ := L.act_assoc b c w
  let ez : F.obj (H.obj z) = G.obj z := L.act_assoc a b z
  let eu : F.obj u₁ = G.obj u := L.act_assoc a b u
  let eA : G.obj u = (L.act p s).obj (A.mulObj (A.mulObj a b) c, w) :=
    L.act_assoc (A.mulObj a b) c w
  let eB := congrArg (fun b' => (L.act p s).obj (b', w)) (A.mul_assoc a b c)
  let eC : F.obj u₂ = (L.act p s).obj (A.mulObj a (A.mulObj b c), w) :=
    L.act_assoc a (A.mulObj b c) w
  let n₁ := (F.map y (H.obj z)).f n
  let t₁ := (H.map z u).f t
  let t₂ := (F.map (H.obj z) u₁).f t₁
  have ht : (E.castHom ez eu).f t₂ = (G.map z u).f t := by
    have h := L.act_assoc_hom a a b b z u ((A.Cat p q).id a) ((A.Cat q r).id b) t
    have hId : ((A.hcomp p q r).map (a, b) (a, b)).f
        ((A.Cat p q).id a ⊗ₜ[k] (A.Cat q r).id b) = (A.Cat p r).id (A.mulObj a b) :=
      (A.hcomp p q r).map_id (a, b)
    exact h.trans (congrArg (fun i => (L.act p r).onTensor i t) hId)
  have hF : (F.map y u₂).f (((L.Cat q).castHom (rfl : y = y) ue).f
        ((L.Cat q).compL y (H.obj z) u₁ t₁ n)) =
      (E.castHom (rfl : F.obj y = F.obj y) (congrArg F.obj ue)).f
        (E.compL (F.obj y) (F.obj (H.obj z)) (F.obj u₁) t₂ n₁) :=
    (F.map_castHom (rfl : y = y) ue _).trans
      (congrArg (E.castHom (rfl : F.obj y = F.obj y) (congrArg F.obj ue)).f
        (F.map_comp y (H.obj z) u₁ n t₁))
  let lhsE := (eu.trans eA).trans eB
  let rhsE := (congrArg F.obj ue).trans eC
  have hl :
      (L.castCoefficient x w (A.mul_assoc a b c)).f
          (L.composeRaw x z w (A.mulObj a b) c (L.composeRaw x y z a b m n) t) =
        (E.castHom (rfl : x = x) lhsE).f
          (E.compL x (F.obj (H.obj z)) (F.obj u₁) t₂
            (E.compL x (F.obj y) (F.obj (H.obj z)) n₁ m)) := by
    let j := E.compL x (F.obj y) (F.obj (H.obj z)) n₁ m
    change (E.castHom (rfl : x = x) eB).f ((E.castHom (rfl : x = x) eA).f
      (E.compL x (G.obj z) (G.obj u) ((G.map z u).f t) ((E.castHom (rfl : x = x) ez).f j))) = _
    refine (congrArg (fun v => (E.castHom (rfl : x = x) eB).f ((E.castHom (rfl : x = x) eA).f
      (E.compL x (G.obj z) (G.obj u) v ((E.castHom (rfl : x = x) ez).f j)))) ht.symm).trans ?_
    refine (congrArg (fun v => (E.castHom (rfl : x = x) eB).f
      ((E.castHom (rfl : x = x) eA).f v)) (E.castHom_comp_f (rfl : x = x) ez eu t₂ j).symm).trans ?_
    let v := E.compL x (F.obj (H.obj z)) (F.obj u₁) t₂ j
    refine (congrArg (E.castHom (rfl : x = x) eB).f
      (LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp (rfl : x = x)
        (rfl : x = x) eu eA)) v)).trans ?_
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp (rfl : x = x) (rfl : x = x) (eu.trans eA) eB)) v
  have hr :
      L.composeRaw x y w a (A.mulObj b c) m (L.composeRaw y z w b c n t) =
        (E.castHom (rfl : x = x) rhsE).f
          (E.compL x (F.obj y) (F.obj u₁)
            (E.compL (F.obj y) (F.obj (H.obj z)) (F.obj u₁) t₂ n₁) m) := by
    change (E.castHom (rfl : x = x) eC).f
      (E.compL x (F.obj y) (F.obj u₂) ((F.map y u₂).f
        (((L.Cat q).castHom (rfl : y = y) ue).f ((L.Cat q).compL y (H.obj z) u₁ t₁ n))) m) = _
    refine (congrArg (fun j => (E.castHom (rfl : x = x) eC).f
      (E.compL x (F.obj y) (F.obj u₂) j m)) hF).trans ?_
    refine (congrArg (E.castHom (rfl : x = x) eC).f
      (E.castHom_comp_f (rfl : x = x) (rfl : F.obj y = F.obj y) (congrArg F.obj ue)
        (E.compL (F.obj y) (F.obj (H.obj z)) (F.obj u₁) t₂ n₁) m).symm).trans ?_
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp (rfl : x = x)
      (rfl : x = x) (congrArg F.obj ue) eC)) _
  exact hl.trans ((congrArg (E.castHom (rfl : x = x) lhsE).f
    (E.assoc x (F.obj y) (F.obj (H.obj z)) (F.obj u₁) m n₁ t₂).symm).trans hr.symm)

open BarShuffle

/-- Coefficient composition is associative after reassociating the seam bands (F l.562–576). -/
theorem RightFamily.composeCoefficients_assoc {p q r s : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (z : (R.Cat r).Obj) (w : (R.Cat s).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj) (c : (A.Cat r s).Obj)
    {m : ((R.homModule x y).obj a).V} {n : ((R.homModule y z).obj b).V}
    {t : ((R.homModule z w).obj c).V} {hm qm hn qn ht qt : ℤ}
    (hm_mem : m ∈ ((R.homModule x y).obj a).deg hm qm)
    (hn_mem : n ∈ ((R.homModule y z).obj b).deg hn qn)
    (ht_mem : t ∈ ((R.homModule z w).obj c).deg ht qt) :
    (R.castCoefficient x w (A.mul_assoc a b c)).f
        ((R.composeCoefficients x z w (A.mulObj a b) c).f
          ((R.composeCoefficients x y z a b).f (m ⊗ₜ[k] n) ⊗ₜ[k] t)) =
      (R.composeCoefficients x y w a (A.mulObj b c)).f
        (m ⊗ₜ[k] (R.composeCoefficients y z w b c).f (n ⊗ₜ[k] t)) := by
  let mn := (R.composeCoefficients x y z a b).f (m ⊗ₜ[k] n)
  let nt := (R.composeCoefficients y z w b c).f (n ⊗ₜ[k] t)
  have hmn : mn ∈ ((R.homModule x z).obj (A.mulObj a b)).deg (hm + hn) (qm + qn) :=
    (R.composeCoefficients x y z a b).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hm_mem hn_mem rfl rfl)
  have hnt : nt ∈ ((R.homModule y w).obj (A.mulObj b c)).deg (hn + ht) (qn + qt) :=
    (R.composeCoefficients y z w b c).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hn_mem ht_mem rfl rfl)
  let e := R.castCoefficient x w (A.mul_assoc a b c)
  change e.f ((R.composeCoefficients x z w (A.mulObj a b) c).f (mn ⊗ₜ[k] t)) =
    (R.composeCoefficients x y w a (A.mulObj b c)).f (m ⊗ₜ[k] nt)
  rw [R.composeCoefficients_tmul x z w (A.mulObj a b) c hmn ht_mem,
    R.composeCoefficients_tmul x y w a (A.mulObj b c) hm_mem hnt, map_zsmul]
  change (Int.negOnePow ((hm + hn) * ht) : ℤ) • e.f
    (R.composeRaw x z w (A.mulObj a b) c mn t) =
    (Int.negOnePow (hm * (hn + ht)) : ℤ) • R.composeRaw x y w a (A.mulObj b c) m nt
  dsimp only [mn, nt]
  rw [R.composeCoefficients_tmul x y z a b hm_mem hn_mem,
    R.composeCoefficients_tmul y z w b c hn_mem ht_mem]
  change (Int.negOnePow ((hm + hn) * ht) : ℤ) • e.f
      (R.composeRaw x z w (A.mulObj a b) c
        ((Int.negOnePow (hm * hn) : ℤ) • R.composeRaw x y z a b m n) t) =
    (Int.negOnePow (hm * (hn + ht)) : ℤ) •
      R.composeRaw x y w a (A.mulObj b c) m
        ((Int.negOnePow (hn * ht) : ℤ) • R.composeRaw y z w b c n t)
  have hl (m' : ((R.homModule x z).obj (A.mulObj a b)).V) (j : ℤ) :
      R.composeRaw x z w (A.mulObj a b) c (j • m') t =
        j • R.composeRaw x z w (A.mulObj a b) c m' t := by
    simp only [RightFamily.composeRaw, DGFunctor.onTensor, zsmul_tmul'', map_zsmul]
  have hr (t' : ((R.homModule y w).obj (A.mulObj b c)).V) (j : ℤ) :
      R.composeRaw x y w a (A.mulObj b c) m (j • t') =
        j • R.composeRaw x y w a (A.mulObj b c) m t' := by
    simp only [RightFamily.composeRaw, map_zsmul, LinearMap.smul_apply]
  rw [hl, hr, map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hExp : (hm + hn) * ht + hm * hn = hm * (hn + ht) + hn * ht := by ring
  rw [hExp]
  exact congrArg ((Int.negOnePow _ : ℤ) • ·) (R.composeRaw_assoc x y z w a b c m n t)

/-- Coefficient composition is associative after reassociating the seam bands (F l.562–576). -/
theorem LeftFamily.composeCoefficients_assoc {p q r s : A.Conf} (R : A.LeftFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (z : (R.Cat r).Obj) (w : (R.Cat s).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj) (c : (A.Cat r s).Obj)
    {m : ((R.homModule x y).obj a).V} {n : ((R.homModule y z).obj b).V}
    {t : ((R.homModule z w).obj c).V} {hm qm hn qn ht qt : ℤ}
    (hm_mem : m ∈ ((R.homModule x y).obj a).deg hm qm)
    (hn_mem : n ∈ ((R.homModule y z).obj b).deg hn qn)
    (ht_mem : t ∈ ((R.homModule z w).obj c).deg ht qt) :
    (R.castCoefficient x w (A.mul_assoc a b c)).f
        ((R.composeCoefficients x z w (A.mulObj a b) c).f
          ((R.composeCoefficients x y z a b).f (m ⊗ₜ[k] n) ⊗ₜ[k] t)) =
      (R.composeCoefficients x y w a (A.mulObj b c)).f
        (m ⊗ₜ[k] (R.composeCoefficients y z w b c).f (n ⊗ₜ[k] t)) := by
  let mn := (R.composeCoefficients x y z a b).f (m ⊗ₜ[k] n)
  let nt := (R.composeCoefficients y z w b c).f (n ⊗ₜ[k] t)
  have hmn : mn ∈ ((R.homModule x z).obj (A.mulObj a b)).deg (hm + hn) (qm + qn) :=
    (R.composeCoefficients x y z a b).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hm_mem hn_mem rfl rfl)
  have hnt : nt ∈ ((R.homModule y w).obj (A.mulObj b c)).deg (hn + ht) (qn + qt) :=
    (R.composeCoefficients y z w b c).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hn_mem ht_mem rfl rfl)
  let e := R.castCoefficient x w (A.mul_assoc a b c)
  change e.f ((R.composeCoefficients x z w (A.mulObj a b) c).f (mn ⊗ₜ[k] t)) =
    (R.composeCoefficients x y w a (A.mulObj b c)).f (m ⊗ₜ[k] nt)
  rw [R.composeCoefficients_tmul x z w (A.mulObj a b) c hmn ht_mem,
    R.composeCoefficients_tmul x y w a (A.mulObj b c) hm_mem hnt, map_zsmul]
  change (Int.negOnePow ((hm + hn) * ht) : ℤ) • e.f
    (R.composeRaw x z w (A.mulObj a b) c mn t) =
    (Int.negOnePow (hm * (hn + ht)) : ℤ) • R.composeRaw x y w a (A.mulObj b c) m nt
  dsimp only [mn, nt]
  rw [R.composeCoefficients_tmul x y z a b hm_mem hn_mem,
    R.composeCoefficients_tmul y z w b c hn_mem ht_mem]
  change (Int.negOnePow ((hm + hn) * ht) : ℤ) • e.f
      (R.composeRaw x z w (A.mulObj a b) c
        ((Int.negOnePow (hm * hn) : ℤ) • R.composeRaw x y z a b m n) t) =
    (Int.negOnePow (hm * (hn + ht)) : ℤ) •
      R.composeRaw x y w a (A.mulObj b c) m
        ((Int.negOnePow (hn * ht) : ℤ) • R.composeRaw y z w b c n t)
  have hl (m' : ((R.homModule x z).obj (A.mulObj a b)).V) (j : ℤ) :
      R.composeRaw x z w (A.mulObj a b) c (j • m') t =
        j • R.composeRaw x z w (A.mulObj a b) c m' t := by
    simp only [LeftFamily.composeRaw, map_zsmul]
  have hr (t' : ((R.homModule y w).obj (A.mulObj b c)).V) (j : ℤ) :
      R.composeRaw x y w a (A.mulObj b c) m (j • t') =
        j • R.composeRaw x y w a (A.mulObj b c) m t' := by
    simp only [LeftFamily.composeRaw, DGFunctor.onTensor, tmul_zsmul'', map_zsmul,
      LinearMap.smul_apply]
  rw [hl, hr, map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hExp : (hm + hn) * ht + hm * hn = hm * (hn + ht) + hn * ht := by ring
  rw [hExp]
  exact congrArg ((Int.negOnePow _ : ℤ) • ·) (R.composeRaw_assoc x y z w a b c m n t)

end ExoticS4.Strict.DGBicat
