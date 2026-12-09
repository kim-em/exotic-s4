/-
A central element of a dg category acts on the two-sided bar construction through the right
module and through the left module by homotopic chain maps (paper F, proof of Lemma 6.4,
F l.≈3781-3787).
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarMapRight
public import ExoticS4.Lib.Homological.Cohomology

/-!
# Central elements act homotopically at the two ends of the bar construction

In the proof of Lemma F:6.4 (F l.≈3781-3787) a coefficient that is central in the graded category
of indices acts on the two outside modules of the two-sided bar construction, and "the signed sum
of insertions of that coefficient at the successive vertices of a bar word gives a homotopy
between the two actions". This file proves this statement for a dg category `C`.

A `DGCat.CentralElement C` is a family `z a ∈ Hom(a, a)` of closed elements of bidegree `(0, 0)`
with `z b ∘ f = f ∘ z a` for every arrow `f : a → b`, that is, a closed degree-zero natural
endomorphism of the identity of `C`. It acts on every left module (`CentralElement.leftHom`,
`x ↦ z • x`) and on every right module (`CentralElement.rightHom`, `m ↦ m • z`) by module maps,
so it induces two chain endomorphisms of `M ⊗^L_C L`.

The homotopy inserts `z` at every vertex of a bar word:
`m ⊗ sa₁ ⊗ ⋯ ⊗ sa_s ⊗ x ↦ Σᵢ ± σm ⊗ sa'₁ ⊗ ⋯ ⊗ sa'ᵢ ⊗ sz ⊗ sa_{i+1} ⊗ ⋯ ⊗ sa_s ⊗ x`. It is
built by recursion on the bar length (`CentralElement.insT`): at length zero `x ↦ sz ⊗ x`, and
one step up `sa ⊗ t ↦ sz ⊗ sa ⊗ t - sσa ⊗ H t` (`CentralElement.insStep`).

* `CentralElement.barFace_insT`: on the one-sided bar, `β H + H β` is the action of `z` on the
  left module at the right end of the word; the action at the left end cancels by centrality.
* `CentralElement.barHomotopy_comm`: on `M ⊗^L_C L`, `D h + h D` is the action of `z` through
  `L` minus the action of `z` through `M`.
* `CentralElement.barMap_mapH_eq`: the two actions agree on cohomology (on the Tor page in the
  application of F l.≈3784-3785).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace DGCat

variable {C : DGCat k}

/-- A central element of a dg category: a family of closed endomorphisms `z a : a → a` of
bidegree `(0, 0)` that commute with every arrow, `z b ∘ f = f ∘ z a` for `f : a → b`. Equivalently,
a closed degree-zero natural endomorphism of the identity functor of `C`. -/
structure CentralElement (C : DGCat k) where
  /-- The component at an object. -/
  z : ∀ a, (C.Hom a a).V
  /-- Each component has bidegree `(0, 0)`. -/
  z_mem : ∀ a, z a ∈ (C.Hom a a).deg 0 0
  /-- Each component is closed. -/
  d_z : ∀ a, (C.Hom a a).d (z a) = 0
  /-- Centrality: `z b ∘ f = f ∘ z a` for every arrow `f : a → b`. -/
  comm : ∀ a b (f : (C.Hom a b).V), C.compL a b b (z b) f = C.compL a a b f (z a)

namespace CentralElement

variable (z : C.CentralElement)

theorem sgn_z (a : C.Obj) : (C.Hom a a).sgn (z.z a) = z.z a := by
  rw [(C.Hom a a).sgn_deg 0 0 _ (z.z_mem a)]
  simp

/-! ### The actions on modules -/

/-- The action of a central element on a left module, `x ↦ z • x`. -/
def leftHom (L : C.LeftModule) : L.Hom L where
  app a :=
    { f := L.actL a a (z.z a)
      comm := LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, L.d_actL, z.d_z, z.sgn_z, map_zero,
          LinearMap.zero_apply, zero_add]
      deg_le := fun h q _ hx => L.actL_mem a a (z.z_mem a) hx (zero_add h) (zero_add q) }
  natural a b f x := by
    change L.actL b b (z.z b) (L.actL a b f x) = L.actL a b f (L.actL a a (z.z a) x)
    rw [L.actL_actL, L.actL_actL, z.comm]

theorem leftHom_app (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V) :
    ((z.leftHom L).app a).f x = L.actL a a (z.z a) x := rfl

/-- The action of a central element on a right module, `m ↦ m • z`. -/
def rightHom (M : C.RightModule) : M.Hom M where
  app a :=
    { f := (M.actR a a).flip (z.z a)
      comm := LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, M.d_actR, z.d_z, map_zero,
          add_zero]
      deg_le := fun h q _ hx => M.actR_mem a a hx (z.z_mem a) (add_zero h) (add_zero q) }
  natural a b f x := by
    change M.actR a a (M.actR a b x f) (z.z a) = M.actR a b (M.actR b b x (z.z b)) f
    rw [M.actR_actR, M.actR_actR, z.comm]

theorem rightHom_app (M : C.RightModule) (a : C.Obj) (m : (M.obj a).V) :
    ((z.rightHom M).app a).f m = M.actR a a m (z.z a) := rfl

/-! ### Insertion into one-sided bar words -/

/-- One recursion step of the insertion of `z` into bar words: from `H : W → Φ W` build
`Φ W → Φ (Φ W)`, `sa ⊗ t ↦ sz ⊗ sa ⊗ t - sσa ⊗ H t`. -/
noncomputable def insStep (W : C.Obj → GComplex k) (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (c : C.Obj) : (barStep C W c).V →ₗ[k] (barStep C (barStep C W) c).V :=
  barGen C (barStep C W) c c (z.z c) + mapStep true H c

theorem insStep_apply (W : C.Obj → GComplex k) (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (c : C.Obj) (t : (barStep C W c).V) :
    z.insStep W H c t = barGen C (barStep C W) c c (z.z c) t + mapStep true H c t := rfl

theorem insStep_gen (W : C.Obj → GComplex k) (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (c c' : C.Obj) (a : (C.Hom c' c).V) (y : (W c').V) :
    z.insStep W H c (barGen C W c c' a y) =
      barGen C (barStep C W) c c (z.z c) (barGen C W c c' a y) -
        barGen C (barStep C W) c c' ((C.Hom c' c).sgn a) (H c' y) := by
  rw [insStep_apply, mapStep_gen, spar_true, map_neg, LinearMap.neg_apply, sub_eq_add_neg]

theorem insStep_barMulL (W : C.Obj → GComplex k) (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (c c' : C.Obj) (a : (C.Hom c' c).V) (u : (barStep C W c').V) :
    z.insStep W H c (barMulL C W c c' a u) =
      barGen C (barStep C W) c c (z.z c) (barMulL C W c c' a u) +
        barMulL C (barStep C W) c c' ((C.Hom c' c).sgn a) (mapStep true H c' u) := by
  rw [insStep_apply, mapStep_mul, par_true]

theorem barMulL_insStep (W : C.Obj → GComplex k) (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (c c' : C.Obj) (a : (C.Hom c' c).V) (u : (barStep C W c').V) :
    barMulL C (barStep C W) c c' a (z.insStep W H c' u) =
      barGen C (barStep C W) c c' (C.compL c' c' c ((C.Hom c' c).sgn a) (z.z c')) u +
        barMulL C (barStep C W) c c' a (mapStep true H c' u) := by
  rw [insStep_apply, map_add, barMulL_gen]

/-- Inserting the closed degree-zero element `z` at the front anticommutes with the internal
differentials. -/
theorem d_barGen_z (W : C.Obj → GComplex k) (c : C.Obj) (t : (W c).V) :
    (barStep C W c).d (barGen C W c c (z.z c) t) = -barGen C W c c (z.z c) ((W c).d t) := by
  rw [barStep_d_gen, z.d_z, z.sgn_z, map_zero, LinearMap.zero_apply, neg_zero, zero_sub]

/-- The insertion step anticommutes with the internal differentials if `H` does. -/
theorem d_insStep (W : C.Obj → GComplex k) (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (hH : ∀ c t, (barStep C W c).d (H c t) = -H c ((W c).d t)) (c : C.Obj)
    (t : (barStep C W c).V) :
    (barStep C (barStep C W) c).d (z.insStep W H c t) =
      -z.insStep W H c ((barStep C W c).d t) := by
  have h := mapStep_d true H (fun _ => 0)
    (fun c t => by
      rw [hH, sg_true, neg_one_smul, sub_neg_eq_add, neg_add_cancel, LinearMap.zero_apply]) c t
  rw [sg_true, neg_one_smul, sub_neg_eq_add, mapStep_zero, add_eq_zero_iff_eq_neg] at h
  rw [insStep_apply, insStep_apply, map_add, d_barGen_z, h, neg_add]

/-- **The step of the one-sided homotopy formula.** If `β H + H β = ρ` one level down, then the
same holds one level up, for the next face, the next insertion and `ρ` applied at the right end.
The terms in which `z` is composed with the first arrow cancel by centrality. -/
theorem barFaceStep_insStep (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (ρ : ∀ c, (W c).V →ₗ[k] (W c).V)
    (hH : ∀ c t, barFaceStep C W b c (z.insStep W H c t) + H c (b c t) = mapStep false ρ c t)
    (c : C.Obj) (t : (barStep C (barStep C W) c).V) :
    barFaceStep C (barStep C W) (barFaceStep C W b) c
        (z.insStep (barStep C W) (z.insStep W H) c t) +
      z.insStep W H c (barFaceStep C W b c t) = mapStep false (mapStep false ρ) c t := by
  suffices h : barFaceStep C (barStep C W) (barFaceStep C W b) c ∘ₗ
        z.insStep (barStep C W) (z.insStep W H) c + z.insStep W H c ∘ₗ barFaceStep C W b c =
      mapStep false (mapStep false ρ) c from LinearMap.congr_fun h t
  refine barStep_ext fun c' a u => ?_
  have hu := hH c' u
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, mapStep_gen, spar_false,
    ← hu, map_add]
  simp only [insStep_gen, barFaceStep_gen, barMulL_gen, barMulL_insStep, insStep_barMulL,
    map_sub, GComplex.sgn_sgn, z.sgn_z, z.comm]
  abel

/-- The insertion of `z` into the one-sided bar words of length `s`, a map
`barT L s → barT L (s + 1)`: `x ↦ sz ⊗ x` at length zero, then `insStep`. -/
noncomputable def insT (L : C.LeftModule) :
    ∀ (s : ℕ) (c : C.Obj), (barT L s c).V →ₗ[k] (barT L (s + 1) c).V
  | 0 => fun c => barGen C L.obj c c (z.z c)
  | s + 1 => z.insStep (barT L s) (insT L s)

theorem insT_zero_apply (L : C.LeftModule) (c : C.Obj) (x : (L.obj c).V) :
    z.insT L 0 c x = barGen C L.obj c c (z.z c) x := rfl

/-- The insertion anticommutes with the internal differentials. -/
theorem d_insT (L : C.LeftModule) : ∀ (s : ℕ) (c : C.Obj) (t : (barT L s c).V),
    (barT L (s + 1) c).d (z.insT L s c t) = -z.insT L s c ((barT L s c).d t)
  | 0 => fun c t => z.d_barGen_z L.obj c t
  | s + 1 => z.d_insStep (barT L s) (z.insT L s) (d_insT L s)

/-- The insertion has homological degree `-1` and quantum degree `0`. -/
theorem insT_mem (L : C.LeftModule) : ∀ (s : ℕ) (c : C.Obj) (h q : ℤ) (t : (barT L s c).V),
    t ∈ (barT L s c).deg h q → z.insT L s c t ∈ (barT L (s + 1) c).deg (h + -1) q
  | 0 => fun c h q t ht =>
    barGen_mem L.obj c c (h₁ := -1) (q₁ := 0) (by simpa using z.z_mem c) ht (by ring) (by ring)
  | s + 1 => fun c h q t ht => by
    refine add_mem ?_ (mapStep_deg true (-1) (z.insT L s) (insT_mem L s) c h q t ht)
    refine barStep_deg_le (S := ((barT L (s + 2) c).deg (h + -1) q).comap
      (barGen C (barT L (s + 1)) c c (z.z c))) (fun c' h₁ q₁ a y ha hy => ?_) ht
    exact barGen_mem (barT L (s + 1)) c c (h₁ := -1) (q₁ := 0) (by simpa using z.z_mem c)
      (barGen_mem (barT L s) c c' (h := h) (q := q) ha hy (by ring) (by ring)) (by ring) (by ring)

/-- **The one-sided homotopy formula.** On `barT L (s + 1)`, `β H + H β` is the action of `z` on
the left module, at the right end of the bar word. -/
theorem barFace_insT (L : C.LeftModule) : ∀ (s : ℕ) (c : C.Obj) (t : (barT L (s + 1) c).V),
    barFace L (s + 1) c (z.insT L (s + 1) c t) + z.insT L s c (barFace L s c t) =
      mapT false (fun c => ((z.leftHom L).app c).f) (s + 1) c t
  | 0 => fun c t => by
    change barFaceStep C L.obj (barFaceZero L) c
        (z.insStep L.obj (fun c => barGen C L.obj c c (z.z c)) c t) +
        barGen C L.obj c c (z.z c) (barFaceZero L c t) =
      mapStep false (fun c => ((z.leftHom L).app c).f) c t
    suffices h : barFaceStep C L.obj (barFaceZero L) c ∘ₗ
          z.insStep L.obj (fun c => barGen C L.obj c c (z.z c)) c +
        barGen C L.obj c c (z.z c) ∘ₗ barFaceZero L c =
        mapStep false (fun c => ((z.leftHom L).app c).f) c from LinearMap.congr_fun h t
    refine barStep_ext fun c' a x => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, insStep_gen, barFaceStep_gen,
      barMulL_gen, barFaceZero_gen, mapStep_gen, spar_false, leftHom_app, map_sub,
      GComplex.sgn_sgn, z.sgn_z, z.comm]
    abel
  | s + 1 => z.barFaceStep_insStep (barT L s) (barFace L s) (z.insT L s)
      (mapT false (fun c => ((z.leftHom L).app c).f) s) (barFace_insT L s)

/-! ### The homotopy on the two-sided layers -/

/-- On a layer, the outer faces after the first insertion: `m ⊗ x ↦ m ⊗ z x - (m • z) ⊗ x`. -/
theorem barOuterW_insZero (M : C.RightModule) (L : C.LeftModule) (x : (layerW M L.obj).V) :
    barOuterW M L.obj (barFaceZero L)
        (mapLayerW true M (fun c => barGen C L.obj c c (z.z c)) x) =
      mapLayerW false M (fun c => ((z.leftHom L).app c).f) x -
        mapRLayerW (z.rightHom M) L.obj x := by
  suffices h : barOuterW M L.obj (barFaceZero L) ∘ₗ
        mapLayerW true M (fun c => barGen C L.obj c c (z.z c)) =
      mapLayerW false M (fun c => ((z.leftHom L).app c).f) -
        mapRLayerW (z.rightHom M) L.obj from LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, mapLayerW_gen, barOuterW_gen,
    barFaceZero_gen, barActRightL_gen, mapRLayerW_gen, leftHom_app, rightHom_app, par_true,
    par_false, GComplex.sgn_sgn]

theorem barActRightL_insStep (M : C.RightModule) (W : C.Obj → GComplex k)
    (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V) (c : C.Obj) (m : (M.obj c).V)
    (t : (barStep C W c).V) :
    barActRightL M (barStep C W) c m (z.insStep W H c t) =
      layerGen M (barStep C W) c (M.actR c c ((M.obj c).sgn m) (z.z c)) t +
        barActRightL M (barStep C W) c m (mapStep true H c t) := by
  rw [insStep_apply, map_add, barActRightL_gen]

/-- **The step of the two-sided homotopy formula.** On `M ⊗ Φ W`, the outer faces after the
insertion plus the insertion after the outer faces are `m ⊗ (β H + H β) t - (m • z) ⊗ t`. -/
theorem barOuterW_insStep (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (H : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (x : (layerW M (barStep C W)).V) :
    barOuterW M (barStep C W) (barFaceStep C W b) (mapLayerW true M (z.insStep W H) x) +
        mapLayerW true M H (barOuterW M W b x) =
      mapLayerW false M (fun c => barFaceStep C W b c ∘ₗ z.insStep W H c + H c ∘ₗ b c) x -
        mapRLayerW (z.rightHom M) (barStep C W) x := by
  suffices h : barOuterW M (barStep C W) (barFaceStep C W b) ∘ₗ
        mapLayerW true M (z.insStep W H) + mapLayerW true M H ∘ₗ barOuterW M W b =
      mapLayerW false M (fun c => barFaceStep C W b c ∘ₗ z.insStep W H c + H c ∘ₗ b c) -
        mapRLayerW (z.rightHom M) (barStep C W) from LinearMap.congr_fun h x
  refine layerW_ext₂ fun c c' m a u => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, mapLayerW_gen,
    barOuterW_gen, barActRightL_insStep, barActRightL_gen, mapStep_gen, mapRLayerW_gen,
    rightHom_app, par_true, par_false, spar_true, LinearMap.neg_apply, map_add, map_sub, map_neg,
    GComplex.sgn_sgn, M.sgn_actR]
  abel

/-- The homotopy on the layer of length `s`: `m ⊗ t ↦ σm ⊗ H t`. -/
noncomputable def layerHomotopy (M : C.RightModule) (L : C.LeftModule) (s : ℕ) :
    (barLayer M L s).V →ₗ[k] (barLayer M L (s + 1)).V :=
  mapLayerW true M (z.insT L s)

theorem d_layerHomotopy (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (y : (barLayer M L s).V) :
    (barLayer M L (s + 1)).d (z.layerHomotopy M L s y) =
      -z.layerHomotopy M L s ((barLayer M L s).d y) := by
  have h := mapLayerW_d true M (z.insT L s) (fun _ => 0)
    (fun c t => by
      rw [z.d_insT, sg_true, neg_one_smul, sub_neg_eq_add, neg_add_cancel, LinearMap.zero_apply]) y
  have h0 := mapLayerW_zero (!true) M (W := barT L s) (W' := barT L (s + 1)) y
  rw [sg_true, neg_one_smul, sub_neg_eq_add] at h
  exact eq_neg_of_add_eq_zero_left (h.trans h0)

theorem barOuter_layerHomotopy_zero (M : C.RightModule) (L : C.LeftModule)
    (y : (barLayer M L 0).V) :
    barOuter M L 0 (z.layerHomotopy M L 0 y) =
      mapLayer false M (fun c => ((z.leftHom L).app c).f) 0 y - mapRLayer (z.rightHom M) L 0 y :=
  z.barOuterW_insZero M L y

theorem barOuter_layerHomotopy_succ (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (y : (barLayer M L (s + 1)).V) :
    barOuter M L (s + 1) (z.layerHomotopy M L (s + 1) y) +
        z.layerHomotopy M L s (barOuter M L s y) =
      mapLayer false M (fun c => ((z.leftHom L).app c).f) (s + 1) y -
        mapRLayer (z.rightHom M) L (s + 1) y := by
  change barOuterW M (barT L (s + 1)) (barFace L (s + 1)) (mapLayerW true M (z.insT L (s + 1)) y) +
      mapLayerW true M (z.insT L s) (barOuterW M (barT L s) (barFace L s) y) =
    mapLayerW false M (mapT false (fun c => ((z.leftHom L).app c).f) (s + 1)) y -
      mapRLayerW (z.rightHom M) (barT L (s + 1)) y
  have h1 := z.barOuterW_insStep M (barT L s) (barFace L s) (z.insT L s) y
  have h2 := mapLayerW_congr false M
    (g := fun c => barFaceStep C (barT L s) (barFace L s) c ∘ₗ z.insStep (barT L s) (z.insT L s) c +
      (z.insT L s c ∘ₗ barFace L s c :
        (barStep C (barT L s) c).V →ₗ[k] (barStep C (barT L s) c).V))
    (g' := mapT false (fun c => ((z.leftHom L).app c).f) (s + 1))
    (fun c t => z.barFace_insT L s c t) y
  exact h1.trans (congrArg (· - mapRLayerW (z.rightHom M) (barT L (s + 1)) y) h2)

theorem layerHomotopy_mem (M : C.RightModule) (L : C.LeftModule) (s : ℕ) {h q : ℤ}
    {y : (barLayer M L s).V} (hy : y ∈ (barLayer M L s).deg h q) :
    z.layerHomotopy M L s y ∈ (barLayer M L (s + 1)).deg (h - 1) q := by
  have := mapLayerW_deg true (-1) M (z.insT L s) (z.insT_mem L s) h q y hy
  rwa [← sub_eq_add_neg] at this

/-! ### The homotopy on the bar construction -/

/-- **The homotopy between the two actions of a central element** on `M ⊗^L_C L`: insertion of
`z` at the successive vertices of a bar word, with signs. -/
noncomputable def barHomotopy (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M L).V →ₗ[k] (barTensor M L).V :=
  show (⨁ s : ℕ, (barLayer M L s).V) →ₗ[k] (barTensor M L).V from
    DirectSum.toModule k ℕ _ fun s => barLayerIncl M L (s + 1) ∘ₗ z.layerHomotopy M L s

theorem barHomotopy_incl (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (y : (barLayer M L s).V) :
    z.barHomotopy M L (barLayerIncl M L s y) =
      barLayerIncl M L (s + 1) (z.layerHomotopy M L s y) := by
  change DirectSum.toModule k ℕ _ (fun s => barLayerIncl M L (s + 1) ∘ₗ z.layerHomotopy M L s)
    (DirectSum.lof k ℕ (fun s => (barLayer M L s).V) s y) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- The homotopy has homological degree `-1` and quantum degree `0`. -/
theorem barHomotopy_mem (M : C.RightModule) (L : C.LeftModule) {h q : ℤ}
    {x : (barTensor M L).V} (hx : x ∈ (barTensor M L).deg h q) :
    z.barHomotopy M L x ∈ (barTensor M L).deg (h - 1) q := by
  refine barTensor_deg_le (S := ((barTensor M L).deg (h - 1) q).comap (z.barHomotopy M L))
    (fun s y hy => ?_) hx
  rw [Submodule.mem_comap, barHomotopy_incl]
  exact barLayerIncl_mem M L (s + 1) (z.layerHomotopy_mem M L s hy)

/-- **Central elements act homotopically at the two ends of the bar construction**
(F l.≈3784-3787). For a central element `z`, `D h + h D` is the action of `z` through the left
module minus its action through the right module, where `h = barHomotopy` inserts `z` at the
successive vertices of the bar words. -/
theorem barHomotopy_comm (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M L).d ∘ₗ z.barHomotopy M L + z.barHomotopy M L ∘ₗ (barTensor M L).d =
      (barMap M (z.leftHom L)).f - (barMapRight (z.rightHom M) L).f := by
  refine barTensor_ext fun s y => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, barMap_f,
    barMapRight_f, barMapV_incl, barMapRV_incl, z.barHomotopy_incl]
  rcases s with _ | s
  · rw [barTensor_d_layerIncl_succ, barTensor_d_layerIncl_zero, z.barHomotopy_incl,
      z.d_layerHomotopy, z.barOuter_layerHomotopy_zero, map_neg, map_sub]
    abel
  · rw [barTensor_d_layerIncl_succ, barTensor_d_layerIncl_succ, map_add, z.barHomotopy_incl,
      z.barHomotopy_incl, z.d_layerHomotopy, map_neg]
    rw [← map_sub, ← z.barOuter_layerHomotopy_succ, map_add]
    abel

/-- The actions of a central element through the left and through the right module induce the
same map on the cohomology of `M ⊗^L_C L` (F l.≈3784-3785). -/
theorem barMap_mapH_eq (M : C.RightModule) (L : C.LeftModule) :
    (barMap M (z.leftHom L)).mapH = (barMapRight (z.rightHom M) L).mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, ← sub_eq_zero]
  have hsub := (Submodule.mkQ ((barTensor M L).coboundaries.comap
    (barTensor M L).cocycles.subtype)).map_sub
    ⟨(barMap M (z.leftHom L)).f x, (barMap M (z.leftHom L)).map_closed hx⟩
    ⟨(barMapRight (z.rightHom M) L).f x, (barMapRight (z.rightHom M) L).map_closed hx⟩
  refine hsub.symm.trans ?_
  have hd : (barMap M (z.leftHom L)).f x - (barMapRight (z.rightHom M) L).f x =
      (barTensor M L).d (z.barHomotopy M L x) := by
    have h := LinearMap.congr_fun (z.barHomotopy_comm M L) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, hx, map_zero,
      add_zero] at h
    exact h.symm
  have hc : (barTensor M L).d ((barMap M (z.leftHom L)).f x -
      (barMapRight (z.rightHom M) L).f x) = 0 := by
    rw [hd, GComplex.d_d]
  exact ((barTensor M L).cls_eq_zero_iff_exists _ hc).mpr ⟨_, hd.symm⟩

end CentralElement

end DGCat

end ExoticS4
