/-
Functoriality of the two-sided bar construction in the left module, for module maps of even and
of odd homological degree.
-/
module

public import ExoticS4.Lib.Homological.DGCat

/-!
# Maps of bar constructions induced by maps of left modules

A family of linear maps `g c : L c → L' c` induces a linear map
`barMapV o g : M ⊗^L_C L → M ⊗^L_C L'`. The flag `o : Bool` records the parity of `g`:

* `o = false` (even): `m ⊗ sa₁ ⊗ ⋯ ⊗ sa_s ⊗ x ↦ m ⊗ sa₁ ⊗ ⋯ ⊗ sa_s ⊗ g x`, for `g` with
  `g (a • x) = a • g x`;
* `o = true` (odd): `m ⊗ sa₁ ⊗ ⋯ ⊗ x ↦ σm ⊗ (-sσa₁) ⊗ ⋯ ⊗ (-sσa_s) ⊗ g x`, the Koszul sign of
  moving an odd map past `m` and the shifted arrows, for `g` with `g (a • x) = σa • g x`.

Writing `ε = sg o = ±1`, the main statement is `barMapV_d`:
`D ∘ G - ε • G ∘ D = barMapV (!o) (d ∘ g - ε • g ∘ d)`.
So an even chain map of modules gives a chain map (`barMap`, which proves
`barTensor_mapLeft_exists`, node H.3), and an odd `g` with `d g + g d = e` gives a homotopy-like
map with `D G + G D = barMapV false e`. The odd case is what relates `M ⊗^L cone ψ` to the cone
of `M ⊗^L ψ` (see `ExoticS4.Lib.Homological.DGCat.BarCone`).

The construction is functorial: `barMapV_comp`, `barMapV_id`, `barMapV_zero`.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace DGCat

/-! ### Parity twists -/

/-- The sign `±1` of a parity. -/
def sg (o : Bool) : ℤ := if o then -1 else 1

@[simp] theorem sg_false : sg false = 1 := rfl
@[simp] theorem sg_true : sg true = -1 := rfl

/-- The twist on an unshifted tensor factor: the identity for even maps, `sgn` for odd maps. -/
def par (o : Bool) (A : GComplex k) : A.V →ₗ[k] A.V := if o then A.sgn else LinearMap.id

/-- The twist on a shifted tensor factor: the identity for even maps, `-sgn` for odd maps. -/
def spar (o : Bool) (A : GComplex k) : A.V →ₗ[k] A.V := if o then -A.sgn else LinearMap.id

@[simp] theorem par_false (A : GComplex k) (x : A.V) : par false A x = x := rfl
@[simp] theorem par_true (A : GComplex k) (x : A.V) : par true A x = A.sgn x := rfl
@[simp] theorem spar_false (A : GComplex k) (x : A.V) : spar false A x = x := rfl
@[simp] theorem spar_true (A : GComplex k) (x : A.V) : spar true A x = -A.sgn x := rfl

theorem par_mem (o : Bool) (A : GComplex k) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    par o A x ∈ A.deg h q := by
  cases o
  · exact hx
  · exact A.sgn_mem hx

theorem spar_mem (o : Bool) (A : GComplex k) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    spar o A x ∈ A.deg h q := by
  cases o
  · exact hx
  · exact neg_mem (A.sgn_mem hx)

variable {C : DGCat k}

/-! ### One bar step -/

/-- The map `Φ W → Φ W'` induced by `g : W → W'`: `sa ⊗ t ↦ s(spar a) ⊗ g t`. -/
noncomputable def mapStep (o : Bool) {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V) (c : C.Obj) :
    (barStep C W c).V →ₗ[k] (barStep C W' c).V :=
  show BarStepV C W c →ₗ[k] BarStepV C W' c from
    DirectSum.lmap (fun c' => TensorProduct.map (spar o (C.Hom c' c)) (g c'))

theorem mapStep_gen (o : Bool) {W W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (c c' : C.Obj) (a : (C.Hom c' c).V) (t : (W c').V) :
    mapStep o g c (barGen C W c c' a t) = barGen C W' c c' (spar o (C.Hom c' c) a) (g c' t) := by
  classical
  exact DirectSum.lmap_lof (fun c' => TensorProduct.map (spar o (C.Hom c' c)) (g c')) c'
    (a ⊗ₜ[k] t)

theorem mapStep_comp (o₁ o₂ : Bool) {W W' W'' : C.Obj → GComplex k}
    (g₁ : ∀ c, (W' c).V →ₗ[k] (W'' c).V) (g₂ : ∀ c, (W c).V →ₗ[k] (W' c).V) (c : C.Obj)
    (t : (barStep C W c).V) :
    mapStep o₁ g₁ c (mapStep o₂ g₂ c t) = mapStep (xor o₁ o₂) (fun c => g₁ c ∘ₗ g₂ c) c t := by
  suffices h : mapStep o₁ g₁ c ∘ₗ mapStep o₂ g₂ c = mapStep (xor o₁ o₂) (fun c => g₁ c ∘ₗ g₂ c) c
    from LinearMap.congr_fun h t
  refine barStep_ext fun c' a t => ?_
  cases o₁ <;> cases o₂ <;>
    simp only [LinearMap.comp_apply, mapStep_gen, spar_false, spar_true, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor, map_neg,
      LinearMap.neg_apply, GComplex.sgn_sgn, neg_neg]

theorem mapStep_id {W : C.Obj → GComplex k} (c : C.Obj) (t : (barStep C W c).V) :
    mapStep false (fun c => (LinearMap.id : (W c).V →ₗ[k] (W c).V)) c t = t := by
  suffices h : mapStep false (fun c => (LinearMap.id : (W c).V →ₗ[k] (W c).V)) c = LinearMap.id
    from LinearMap.congr_fun h t
  refine barStep_ext fun c' a t => ?_
  simp only [mapStep_gen, spar_false, LinearMap.id_apply]

theorem mapStep_zero (o : Bool) {W W' : C.Obj → GComplex k} (c : C.Obj)
    (t : (barStep C W c).V) :
    mapStep o (fun c => (0 : (W c).V →ₗ[k] (W' c).V)) c t = 0 := by
  suffices h : mapStep o (fun c => (0 : (W c).V →ₗ[k] (W' c).V)) c = 0
    from LinearMap.congr_fun h t
  refine barStep_ext fun c' a t => ?_
  simp only [mapStep_gen, LinearMap.zero_apply, map_zero]

theorem mapStep_congr (o : Bool) {W W' : C.Obj → GComplex k}
    {g g' : ∀ c, (W c).V →ₗ[k] (W' c).V} (h : ∀ c t, g c t = g' c t) (c : C.Obj)
    (t : (barStep C W c).V) : mapStep o g c t = mapStep o g' c t := by
  obtain rfl : g = g' := funext fun c => LinearMap.ext (h c)
  rfl

/-- The commutator of `mapStep o g` with the differential is `mapStep (!o)` of the commutator
of `g` with the differential. -/
theorem mapStep_d (o : Bool) {W W' : C.Obj → GComplex k} (g e : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (he : ∀ c t, (W' c).d (g c t) - sg o • g c ((W c).d t) = e c t) (c : C.Obj)
    (t : (barStep C W c).V) :
    (barStep C W' c).d (mapStep o g c t) - sg o • mapStep o g c ((barStep C W c).d t) =
      mapStep (!o) e c t := by
  suffices h : (barStep C W' c).d ∘ₗ mapStep o g c -
      sg o • (mapStep o g c ∘ₗ (barStep C W c).d) = mapStep (!o) e c
    from LinearMap.congr_fun h t
  refine barStep_ext fun c' a t => ?_
  have he' := he c' t
  cases o
  · simp only [sg_false, one_smul] at he'
    simp only [sg_false, one_smul, LinearMap.sub_apply, LinearMap.comp_apply, mapStep_gen,
      barStep_d_gen, spar_false, spar_true, Bool.not_false, map_sub, map_neg, ← he',
      LinearMap.neg_apply]
    abel
  · simp only [sg_true, neg_smul, one_smul, sub_neg_eq_add] at he'
    simp only [sg_true, neg_smul, one_smul, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, mapStep_gen, barStep_d_gen, spar_false, spar_true, Bool.not_true,
      map_sub, map_neg, ← he', GComplex.sgn_sgn, GComplex.d_sgn, neg_neg, map_add]
    abel

theorem mapStep_mul (o : Bool) {W W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (c c' : C.Obj) (a : (C.Hom c' c).V) (t : (barStep C W c').V) :
    mapStep o g c (barMulL C W c c' a t) =
      barMulL C W' c c' (par o (C.Hom c' c) a) (mapStep o g c' t) := by
  suffices h : mapStep o g c ∘ₗ barMulL C W c c' a =
      barMulL C W' c c' (par o (C.Hom c' c) a) ∘ₗ mapStep o g c' from LinearMap.congr_fun h t
  refine barStep_ext fun c'' b y => ?_
  cases o <;>
    simp only [LinearMap.comp_apply, mapStep_gen, barMulL_gen, spar_false, spar_true, par_false,
      par_true, C.sgn_compL, GComplex.sgn_sgn, map_neg, LinearMap.map_neg₂,
      LinearMap.neg_apply]

/-- If `g` intertwines the faces `b`, `b'` up to the sign of its parity, so does the next
level. -/
theorem mapStep_face (o : Bool) {W W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (b' : ∀ c, (barStep C W' c).V →ₗ[k] (W' c).V)
    (hb : ∀ c t, g c (b c t) = sg o • b' c (mapStep o g c t)) (c : C.Obj)
    (t : (barStep C (barStep C W) c).V) :
    mapStep o g c (barFaceStep C W b c t) =
      sg o • barFaceStep C W' b' c (mapStep o (mapStep o g) c t) := by
  suffices h : mapStep o g c ∘ₗ barFaceStep C W b c =
      sg o • (barFaceStep C W' b' c ∘ₗ mapStep o (mapStep o g) c) from LinearMap.congr_fun h t
  refine barStep_ext fun c' a t => ?_
  have hb' := hb c' t
  cases o
  · simp only [sg_false, one_smul] at hb' ⊢
    simp only [LinearMap.comp_apply, mapStep_gen, barFaceStep_gen, map_sub, mapStep_mul,
      spar_false, par_false, hb']
  · simp only [sg_true, neg_smul, one_smul] at hb' ⊢
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, mapStep_gen, barFaceStep_gen, map_sub,
      mapStep_mul, spar_true, par_true, hb', map_neg, GComplex.sgn_sgn, neg_neg]

theorem mapStep_deg (o : Bool) (n : ℤ) {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (hg : ∀ c h q t, t ∈ (W c).deg h q → g c t ∈ (W' c).deg (h + n) q) (c : C.Obj) (h q : ℤ)
    (t : (barStep C W c).V) (ht : t ∈ (barStep C W c).deg h q) :
    mapStep o g c t ∈ (barStep C W' c).deg (h + n) q := by
  refine barStep_deg_le (S := ((barStep C W' c).deg (h + n) q).comap (mapStep o g c))
    (fun c' h₁ q₁ a t ha ht => ?_) ht
  rw [Submodule.mem_comap, mapStep_gen]
  exact barGen_mem W' c c' (spar_mem o _ ha) (hg c' _ _ t ht) (by omega) (by omega)

/-! ### All bar lengths -/

/-- The map `barT L s → barT L' s` induced by `g : L → L'`. -/
noncomputable def mapT (o : Bool) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    ∀ (s : ℕ) (c : C.Obj), (barT L s c).V →ₗ[k] (barT L' s c).V
  | 0 => g
  | s + 1 => mapStep o (mapT o g s)

theorem mapT_comp (o₁ o₂ : Bool) {L L' L'' : C.LeftModule}
    (g₁ : ∀ c, (L'.obj c).V →ₗ[k] (L''.obj c).V) (g₂ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    ∀ (s : ℕ) (c : C.Obj) (t : (barT L s c).V),
      mapT o₁ g₁ s c (mapT o₂ g₂ s c t) = mapT (xor o₁ o₂) (fun c => g₁ c ∘ₗ g₂ c) s c t
  | 0 => fun _ _ => rfl
  | s + 1 => fun c t =>
    (mapStep_comp o₁ o₂ (mapT o₁ g₁ s) (mapT o₂ g₂ s) c t).trans
      (mapStep_congr _ (fun c t => mapT_comp o₁ o₂ g₁ g₂ s c t) c t)

theorem mapT_id {L : C.LeftModule} : ∀ (s : ℕ) (c : C.Obj) (t : (barT L s c).V),
    mapT false (fun c => (LinearMap.id : (L.obj c).V →ₗ[k] (L.obj c).V)) s c t = t
  | 0 => fun _ _ => rfl
  | s + 1 => fun c t =>
    (mapStep_congr false (g' := fun _ => LinearMap.id) (fun c t => mapT_id s c t) c t).trans
      (mapStep_id c t)

theorem mapT_zero (o : Bool) {L L' : C.LeftModule} : ∀ (s : ℕ) (c : C.Obj) (t : (barT L s c).V),
    mapT o (fun c => (0 : (L.obj c).V →ₗ[k] (L'.obj c).V)) s c t = 0
  | 0 => fun _ _ => rfl
  | s + 1 => fun c t =>
    (mapStep_congr o (g' := fun _ => 0) (fun c t => mapT_zero o s c t) c t).trans
      (mapStep_zero o c t)

theorem mapT_d (o : Bool) {L L' : C.LeftModule} (g e : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (he : ∀ c x, (L'.obj c).d (g c x) - sg o • g c ((L.obj c).d x) = e c x) :
    ∀ (s : ℕ) (c : C.Obj) (t : (barT L s c).V),
      (barT L' s c).d (mapT o g s c t) - sg o • mapT o g s c ((barT L s c).d t) =
        mapT (!o) e s c t
  | 0 => he
  | s + 1 => mapStep_d o (mapT o g s) (mapT (!o) e s) (mapT_d o g e he s)

/-- The induced maps intertwine the bar faces up to the sign of the parity, provided
`g (a • x) = (par a) • g x`. -/
theorem mapT_face (o : Bool) {L L' : C.LeftModule} (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L'.actL a b (par o (C.Hom a b) f) (g a x)) :
    ∀ (s : ℕ) (c : C.Obj) (t : (barT L (s + 1) c).V),
      mapT o g s c (barFace L s c t) = sg o • barFace L' s c (mapT o g (s + 1) c t)
  | 0 => fun c t => by
    suffices h : g c ∘ₗ barFaceZero L c = sg o • (barFaceZero L' c ∘ₗ mapStep o g c) from
      LinearMap.congr_fun h t
    refine barStep_ext fun c' a x => ?_
    have h := hact c' c a x
    cases o
    · simp only [par_false] at h
      simp only [sg_false, one_smul, LinearMap.comp_apply, barFaceZero_gen, mapStep_gen,
        spar_false, h]
    · simp only [par_true] at h
      simp only [sg_true, neg_smul, one_smul, LinearMap.comp_apply, LinearMap.neg_apply,
        barFaceZero_gen, mapStep_gen, spar_true, h, map_neg, LinearMap.neg_apply, neg_neg]
  | s + 1 => mapStep_face o (mapT o g s) (barFace L s) (barFace L' s) (mapT_face o g hact s)

theorem mapT_deg (o : Bool) (n : ℤ) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hg : ∀ c h q x, x ∈ (L.obj c).deg h q → g c x ∈ (L'.obj c).deg (h + n) q) :
    ∀ (s : ℕ) (c : C.Obj) (h q : ℤ) (t : (barT L s c).V),
      t ∈ (barT L s c).deg h q → mapT o g s c t ∈ (barT L' s c).deg (h + n) q
  | 0 => hg
  | s + 1 => mapStep_deg o n (mapT o g s) (mapT_deg o n g hg s)

/-! ### Layers -/

/-- The map `⨁_c M c ⊗ W c → ⨁_c M c ⊗ W' c` induced by `g : W → W'`:
`m ⊗ t ↦ (par m) ⊗ g t`. -/
noncomputable def mapLayerW (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V) : (layerW M W).V →ₗ[k] (layerW M W').V :=
  show BarLayerV M W →ₗ[k] BarLayerV M W' from
    DirectSum.lmap (fun c => TensorProduct.map (par o (M.obj c)) (g c))

theorem mapLayerW_gen (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V) (c : C.Obj) (m : (M.obj c).V) (t : (W c).V) :
    mapLayerW o M g (layerGen M W c m t) = layerGen M W' c (par o (M.obj c) m) (g c t) := by
  classical
  exact DirectSum.lmap_lof (fun c => TensorProduct.map (par o (M.obj c)) (g c)) c (m ⊗ₜ[k] t)

theorem mapLayerW_comp (o₁ o₂ : Bool) (M : C.RightModule) {W W' W'' : C.Obj → GComplex k}
    (g₁ : ∀ c, (W' c).V →ₗ[k] (W'' c).V) (g₂ : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (x : (layerW M W).V) :
    mapLayerW o₁ M g₁ (mapLayerW o₂ M g₂ x) =
      mapLayerW (xor o₁ o₂) M (fun c => g₁ c ∘ₗ g₂ c) x := by
  suffices h : mapLayerW o₁ M g₁ ∘ₗ mapLayerW o₂ M g₂ =
      mapLayerW (xor o₁ o₂) M (fun c => g₁ c ∘ₗ g₂ c) from LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  cases o₁ <;> cases o₂ <;>
    simp only [LinearMap.comp_apply, mapLayerW_gen, par_false, par_true, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor,
      GComplex.sgn_sgn]

theorem mapLayerW_id (M : C.RightModule) {W : C.Obj → GComplex k} (x : (layerW M W).V) :
    mapLayerW false M (fun c => (LinearMap.id : (W c).V →ₗ[k] (W c).V)) x = x := by
  suffices h : mapLayerW false M (fun c => (LinearMap.id : (W c).V →ₗ[k] (W c).V)) =
      LinearMap.id from LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  simp only [mapLayerW_gen, par_false, LinearMap.id_apply]

theorem mapLayerW_zero (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (x : (layerW M W).V) :
    mapLayerW o M (fun c => (0 : (W c).V →ₗ[k] (W' c).V)) x = 0 := by
  suffices h : mapLayerW o M (fun c => (0 : (W c).V →ₗ[k] (W' c).V)) = 0 from
    LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  simp only [mapLayerW_gen, LinearMap.zero_apply, map_zero]

theorem mapLayerW_congr (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    {g g' : ∀ c, (W c).V →ₗ[k] (W' c).V} (h : ∀ c t, g c t = g' c t) (x : (layerW M W).V) :
    mapLayerW o M g x = mapLayerW o M g' x := by
  obtain rfl : g = g' := funext fun c => LinearMap.ext (h c)
  rfl

theorem mapLayerW_d (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g e : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (he : ∀ c t, (W' c).d (g c t) - sg o • g c ((W c).d t) = e c t) (x : (layerW M W).V) :
    (layerW M W').d (mapLayerW o M g x) - sg o • mapLayerW o M g ((layerW M W).d x) =
      mapLayerW (!o) M e x := by
  suffices h : (layerW M W').d ∘ₗ mapLayerW o M g -
      sg o • (mapLayerW o M g ∘ₗ (layerW M W).d) = mapLayerW (!o) M e
    from LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  have he' := he c t
  cases o
  · simp only [sg_false, one_smul] at he'
    simp only [sg_false, one_smul, LinearMap.sub_apply, LinearMap.comp_apply, mapLayerW_gen,
      layerW_d_gen, par_false, par_true, Bool.not_false, map_add, ← he', map_sub]
    abel
  · simp only [sg_true, neg_smul, one_smul, sub_neg_eq_add] at he'
    simp only [sg_true, neg_smul, one_smul, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, mapLayerW_gen, layerW_d_gen, par_false, par_true, Bool.not_true,
      map_add, ← he', GComplex.sgn_sgn, GComplex.d_sgn, map_neg, LinearMap.neg_apply]
    abel

theorem mapLayerW_outer (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (b' : ∀ c, (barStep C W' c).V →ₗ[k] (W' c).V)
    (hb : ∀ c t, g c (b c t) = sg o • b' c (mapStep o g c t))
    (x : (layerW M (barStep C W)).V) :
    mapLayerW o M g (barOuterW M W b x) =
      sg o • barOuterW M W' b' (mapLayerW o M (mapStep o g) x) := by
  suffices h : mapLayerW o M g ∘ₗ barOuterW M W b =
      sg o • (barOuterW M W' b' ∘ₗ mapLayerW o M (mapStep o g)) from LinearMap.congr_fun h x
  refine layerW_ext₂ fun c c' m a t => ?_
  have hb' := hb c (barGen C W c c' a t)
  cases o
  · simp only [sg_false, one_smul, mapStep_gen, spar_false] at hb'
    simp only [sg_false, one_smul, LinearMap.comp_apply, mapLayerW_gen, barOuterW_gen, map_sub,
      barActRightL_gen, mapStep_gen, par_false, spar_false, hb']
  · simp only [sg_true, neg_smul, one_smul, mapStep_gen, spar_true] at hb'
    simp only [sg_true, neg_smul, one_smul, LinearMap.comp_apply, LinearMap.neg_apply,
      mapLayerW_gen, barOuterW_gen, map_sub, barActRightL_gen, mapStep_gen, par_true,
      spar_true, hb', GComplex.sgn_sgn, M.sgn_actR, map_neg, LinearMap.neg_apply, neg_neg]

theorem mapLayerW_deg (o : Bool) (n : ℤ) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (hg : ∀ c h q t, t ∈ (W c).deg h q → g c t ∈ (W' c).deg (h + n) q) (h q : ℤ)
    (x : (layerW M W).V) (hx : x ∈ (layerW M W).deg h q) :
    mapLayerW o M g x ∈ (layerW M W').deg (h + n) q := by
  refine layerW_deg_le (S := ((layerW M W').deg (h + n) q).comap (mapLayerW o M g))
    (fun c h₁ q₁ m t hm ht => ?_) hx
  rw [Submodule.mem_comap, mapLayerW_gen]
  exact layerGen_mem M W' c (par_mem o _ hm) (hg c _ _ t ht) (by omega) (by omega)

/-! ### The total map -/

/-- The map on the layer of length `s` induced by `g : L → L'`. -/
noncomputable def mapLayer (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) (s : ℕ) :
    (barLayer M L s).V →ₗ[k] (barLayer M L' s).V :=
  mapLayerW o M (mapT o g s)

theorem mapLayer_comp (o₁ o₂ : Bool) (M : C.RightModule) {L L' L'' : C.LeftModule}
    (g₁ : ∀ c, (L'.obj c).V →ₗ[k] (L''.obj c).V) (g₂ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (s : ℕ) (y : (barLayer M L s).V) :
    mapLayer o₁ M g₁ s (mapLayer o₂ M g₂ s y) =
      mapLayer (xor o₁ o₂) M (fun c => g₁ c ∘ₗ g₂ c) s y :=
  (mapLayerW_comp o₁ o₂ M _ _ y).trans
    (mapLayerW_congr _ M (fun c t => mapT_comp o₁ o₂ g₁ g₂ s c t) y)

theorem mapLayer_id (M : C.RightModule) {L : C.LeftModule} (s : ℕ) (y : (barLayer M L s).V) :
    mapLayer false M (fun c => (LinearMap.id : (L.obj c).V →ₗ[k] (L.obj c).V)) s y = y :=
  (mapLayerW_congr false M (g' := fun _ => LinearMap.id) (fun c t => mapT_id s c t) y).trans
    (mapLayerW_id M y)

theorem mapLayer_zero (o : Bool) (M : C.RightModule) {L L' : C.LeftModule} (s : ℕ)
    (y : (barLayer M L s).V) :
    mapLayer o M (fun c => (0 : (L.obj c).V →ₗ[k] (L'.obj c).V)) s y = 0 :=
  (mapLayerW_congr o M (g' := fun _ => 0) (fun c t => mapT_zero o s c t) y).trans
    (mapLayerW_zero o M y)

theorem mapLayer_d (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g e : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (he : ∀ c x, (L'.obj c).d (g c x) - sg o • g c ((L.obj c).d x) = e c x) (s : ℕ)
    (y : (barLayer M L s).V) :
    (barLayer M L' s).d (mapLayer o M g s y) - sg o • mapLayer o M g s ((barLayer M L s).d y) =
      mapLayer (!o) M e s y :=
  mapLayerW_d o M (mapT o g s) (mapT (!o) e s) (mapT_d o g e he s) y

theorem mapLayer_outer (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L'.actL a b (par o (C.Hom a b) f) (g a x)) (s : ℕ)
    (y : (barLayer M L (s + 1)).V) :
    mapLayer o M g s (barOuter M L s y) = sg o • barOuter M L' s (mapLayer o M g (s + 1) y) :=
  mapLayerW_outer o M (mapT o g s) (barFace L s) (barFace L' s) (mapT_face o g hact s) y

theorem barTensor_ext {M : C.RightModule} {L : C.LeftModule} {P : Type} [AddCommGroup P]
    [Module k P] {f g : (barTensor M L).V →ₗ[k] P}
    (h : ∀ s x, f (barLayerIncl M L s x) = g (barLayerIncl M L s x)) : f = g :=
  DirectSum.linearMap_ext k (M := fun s => (barLayer M L s).V)
    fun s => LinearMap.ext fun x => h s x

/-- To show that a degree of the bar construction lies in a submodule it suffices to check the
homogeneous elements of the layers. -/
theorem barTensor_deg_le {M : C.RightModule} {L : C.LeftModule} {h q : ℤ}
    {S : Submodule k (barTensor M L).V}
    (hS : ∀ s (x : (barLayer M L s).V), x ∈ (barLayer M L s).deg h q →
      barLayerIncl M L s x ∈ S) : (barTensor M L).deg h q ≤ S :=
  GComplex.sum_deg_le (A := barLayer M L) fun s x hx => by
    have := hS s x hx
    rwa [barLayerIncl_eq] at this

/-- The linear map `M ⊗^L_C L → M ⊗^L_C L'` induced by a family of linear maps `g : L → L'` of
parity `o`. -/
noncomputable def barMapV (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) : (barTensor M L).V →ₗ[k] (barTensor M L').V :=
  show (⨁ s : ℕ, (barLayer M L s).V) →ₗ[k] (⨁ s : ℕ, (barLayer M L' s).V) from
    DirectSum.lmap (fun s => mapLayer o M g s)

theorem barMapV_incl (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) (s : ℕ) (x : (barLayer M L s).V) :
    barMapV o M g (barLayerIncl M L s x) = barLayerIncl M L' s (mapLayer o M g s x) :=
  DirectSum.lmap_lof (fun s => mapLayer o M g s) s x

theorem barMapV_comp (o₁ o₂ : Bool) (M : C.RightModule) {L L' L'' : C.LeftModule}
    (g₁ : ∀ c, (L'.obj c).V →ₗ[k] (L''.obj c).V) (g₂ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (x : (barTensor M L).V) :
    barMapV o₁ M g₁ (barMapV o₂ M g₂ x) = barMapV (xor o₁ o₂) M (fun c => g₁ c ∘ₗ g₂ c) x := by
  suffices h : barMapV o₁ M g₁ ∘ₗ barMapV o₂ M g₂ =
      barMapV (xor o₁ o₂) M (fun c => g₁ c ∘ₗ g₂ c) from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rw [LinearMap.comp_apply, barMapV_incl, barMapV_incl, barMapV_incl, mapLayer_comp]

theorem barMapV_id (M : C.RightModule) {L : C.LeftModule} (x : (barTensor M L).V) :
    barMapV false M (fun c => (LinearMap.id : (L.obj c).V →ₗ[k] (L.obj c).V)) x = x := by
  suffices h : barMapV false M (fun c => (LinearMap.id : (L.obj c).V →ₗ[k] (L.obj c).V)) =
      LinearMap.id from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rw [barMapV_incl, mapLayer_id, LinearMap.id_apply]

theorem barMapV_zero (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (x : (barTensor M L).V) :
    barMapV o M (fun c => (0 : (L.obj c).V →ₗ[k] (L'.obj c).V)) x = 0 := by
  suffices h : barMapV o M (fun c => (0 : (L.obj c).V →ₗ[k] (L'.obj c).V)) = 0 from
    LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rw [barMapV_incl, mapLayer_zero, map_zero, LinearMap.zero_apply]

theorem barMapV_congr (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    {g g' : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V} (h : ∀ c t, g c t = g' c t)
    (x : (barTensor M L).V) : barMapV o M g x = barMapV o M g' x := by
  obtain rfl : g = g' := funext fun c => LinearMap.ext (h c)
  rfl

/-- **The commutator of an induced map with the total differential.** For `g` of parity `o`
with `g (a • x) = (par a) • g x` and `d ∘ g - ε • g ∘ d = e`, where `ε = sg o`:
`D ∘ G - ε • G ∘ D = barMapV (!o) e`. -/
theorem barMapV_d (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g e : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L'.actL a b (par o (C.Hom a b) f) (g a x))
    (he : ∀ c x, (L'.obj c).d (g c x) - sg o • g c ((L.obj c).d x) = e c x)
    (x : (barTensor M L).V) :
    (barTensor M L').d (barMapV o M g x) - sg o • barMapV o M g ((barTensor M L).d x) =
      barMapV (!o) M e x := by
  suffices h : (barTensor M L').d ∘ₗ barMapV o M g -
      sg o • (barMapV o M g ∘ₗ (barTensor M L).d) = barMapV (!o) M e from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rcases s with _ | s
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      barMapV_incl, barMapV_incl, barTensor_d_layerIncl_zero, barTensor_d_layerIncl_zero,
      barMapV_incl, ← mapLayer_d o M g e he 0 y, map_sub, map_zsmul]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      barMapV_incl, barMapV_incl, barTensor_d_layerIncl_succ, barTensor_d_layerIncl_succ,
      map_add, barMapV_incl, barMapV_incl, mapLayer_outer o M g hact s y,
      ← mapLayer_d o M g e he (s + 1) y, map_sub, map_zsmul, map_zsmul, smul_add]
    cases o
    · simp only [sg_false, one_smul]
      abel
    · simp only [sg_true, neg_smul, one_smul, neg_neg]
      abel

theorem barMapV_deg (o : Bool) (n : ℤ) (M : C.RightModule) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hg : ∀ c h q x, x ∈ (L.obj c).deg h q → g c x ∈ (L'.obj c).deg (h + n) q) (h q : ℤ)
    (x : (barTensor M L).V) (hx : x ∈ (barTensor M L).deg h q) :
    barMapV o M g x ∈ (barTensor M L').deg (h + n) q := by
  refine barTensor_deg_le (S := ((barTensor M L').deg (h + n) q).comap (barMapV o M g))
    (fun s y hy => ?_) hx
  rw [Submodule.mem_comap, barMapV_incl]
  exact barLayerIncl_mem M L' s
    (mapLayerW_deg o n M (mapT o g s) (mapT_deg o n g hg s) h q y hy)

theorem barPair_tmul (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) (m : (M.obj c).V)
    (x : (L.obj c).V) :
    (barPair M L c).f (m ⊗ₜ[k] x) = barLayerIncl M L 0 (layerGen M L.obj c m x) := rfl

theorem barMapV_pair (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V) :
    barMapV o M g ((barPair M L c).f (m ⊗ₜ[k] x)) =
      (barPair M L' c).f (par o (M.obj c) m ⊗ₜ[k] g c x) := by
  rw [barPair_tmul, barPair_tmul]
  exact (barMapV_incl o M g 0 _).trans
    (congrArg (barLayerIncl M L' 0) (mapLayerW_gen o M (mapT o g 0) c m x))

/-- The chain map `M ⊗^L_C L → M ⊗^L_C L'` induced by a map of left modules. -/
noncomputable def barMap (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') :
    GComplex.Hom (barTensor M L) (barTensor M L') where
  f := barMapV false M (fun c => (φ.app c).f)
  comm := by
    refine LinearMap.ext fun x => ?_
    have h := barMapV_d false M (fun c => (φ.app c).f) (fun _ => 0)
      (fun a b f x => φ.app_actL a b f x)
      (fun c x => by
        rw [sg_false, one_smul, ← (φ.app c).comm_apply, sub_self]
        rfl) x
    rw [sg_false, one_smul, barMapV_zero, sub_eq_zero] at h
    exact h.symm
  deg_le := fun h q x hx => by
    have := barMapV_deg false 0 M (fun c => (φ.app c).f)
      (fun c h q x hx => by rw [add_zero]; exact (φ.app c).deg_le h q hx) h q x hx
    rwa [add_zero] at this

theorem barMap_f (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    (x : (barTensor M L).V) :
    (barMap M φ).f x = barMapV false M (fun c => (φ.app c).f) x := rfl

theorem barMap_pair (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) :
    (barMap M φ).f ((barPair M L c).f (m ⊗ₜ[k] x)) =
      (barPair M L' c).f (m ⊗ₜ[k] (φ.app c).f x) :=
  barMapV_pair false M (fun c => (φ.app c).f) c m x

/-- Functoriality of the bar construction in the left variable. -/
theorem barTensor_mapLeft_exists (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') :
    ∃ Φ : GComplex.Hom (barTensor M L) (barTensor M L'),
      ∀ (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V),
        Φ.f ((barPair M L c).f (m ⊗ₜ x)) = (barPair M L' c).f (m ⊗ₜ (φ.app c).f x) :=
  ⟨barMap M φ, barMap_pair M φ⟩

end DGCat

end ExoticS4
