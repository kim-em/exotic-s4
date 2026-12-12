module

public import ExoticS4.Lib.Gluing.SweepAlgebra.CollisionFiltration
public import ExoticS4.Lib.Homological.Acyclic
public import ExoticS4.Lib.Strict.LowerWidthQuotient
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Module

/-!
# Finite-order nilpotent reduction for cones, acyclicity, and generation

Algebraic consequences of Paper F Sections 3.5–3.6 (F l.2122–2152):

1. **Bigraded complexes (`GComplex k`):**
   Over any commutative ring `k`, a chain map is a quasi-isomorphism if and only if its cone is
   acyclic. For a (locally) nilpotent chain endomorphism `ε`, acyclicity of `A` is detected by
   acyclicity of `cone ε`, and a chain map commuting with (locally) nilpotent endomorphisms is a
   quasi-isomorphism if and only if the induced map on cones is a quasi-isomorphism. Base change
   along `Localization.Away s` preserves acyclicity and quasi-isomorphisms.
2. **Triangulated categories and monic collision filtrations:**
   In any triangulated category, a nilpotent endomorphism whose cone lies in a thick subcategory
   `Q` forces the object itself into `Q`. Using `CollisionFiltration`, an isomorphism, zero-object
   vanishing, thick-subcategory membership, or Verdier cone membership on the reduced fibre
   `collisionFibre p` (for monic `p`) extends to every finite order `collisionFibre (p ^ n)` and
   every finite product of monic factors (allowing repeated centers), compatibly with all
   divisibility reduction maps `q ∣ p`.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra

open Polynomial CategoryTheory Limits Pretriangulated

/-! ### Section 1: Finite-order nilpotent reduction on bigraded complexes (F l.2131–2152) -/

section GComplexReduction

variable {k : Type} [CommRing k]

/-- A chain map whose cone is acyclic is a quasi-isomorphism, over any commutative ring
(F l.2131–2152). -/
theorem quasiIso_of_acyclic_cone {A B : GComplex k} (φ : GComplex.Hom A B)
    (hcone : (GComplex.cone φ).Acyclic) : φ.QuasiIso := by
  constructor
  · intro ξ₁ ξ₂ hξ
    suffices h0 : ξ₁ - ξ₂ = 0 from sub_eq_zero.mp h0
    obtain ⟨a, ha, ha_eq⟩ := GComplex.exists_cls (ξ₁ - ξ₂)
    rw [← ha_eq]
    have hmap : φ.mapH (A.cls a ha) = 0 := by
      rw [ha_eq, map_sub, hξ, sub_self]
    rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hmap
    obtain ⟨b, hb⟩ := hmap
    have hc : (GComplex.cone φ).d ((a, -b) : A.V × B.V) = 0 := by
      rw [GComplex.cone_d_apply]
      ext <;> simp [ha, hb]
    obtain ⟨⟨a', b'⟩, he⟩ := hcone.cycle_bounds (a, -b) hc
    rw [GComplex.cone_d_apply] at he
    have ha' : -A.d a' = a := congrArg Prod.fst he
    exact (GComplex.cls_eq_zero_iff_exists A a ha).mpr ⟨-a', by rw [map_neg, ha']⟩
  · intro η
    obtain ⟨b, hb, rfl⟩ := GComplex.exists_cls η
    have hc : (GComplex.cone φ).d ((0, b) : A.V × B.V) = 0 := by
      rw [GComplex.cone_d_apply]
      ext <;> simp [hb]
    obtain ⟨⟨a', b'⟩, he⟩ := hcone.cycle_bounds (0, b) hc
    rw [GComplex.cone_d_apply] at he
    have ha' : A.d a' = 0 := neg_eq_zero.mp (congrArg Prod.fst he)
    have hb' : φ.f a' + B.d b' = b := congrArg Prod.snd he
    refine ⟨A.cls a' ha', ?_⟩
    rw [GComplex.Hom.mapH_cls]
    unfold GComplex.cls
    rw [Submodule.Quotient.eq]
    refine ⟨-b', ?_⟩
    simp only [map_neg, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
    rw [← hb']
    abel

/-- Over any commutative ring, a chain map is a quasi-isomorphism if and only if its cone is
acyclic (F l.2131–2152). -/
theorem quasiIso_iff_acyclic_cone {A B : GComplex k} (φ : GComplex.Hom A B) :
    φ.QuasiIso ↔ (GComplex.cone φ).Acyclic :=
  ⟨fun h => GComplex.Hom.acyclic_cone φ h, quasiIso_of_acyclic_cone φ⟩

/-- Nilpotent Nakayama for complexes: if a chain endomorphism `ε` acts locally nilpotently on
cohomology and `cone ε` is acyclic, then `A` is acyclic (F l.2131–2152). -/
theorem acyclic_of_cone_acyclic_of_locallyNilpotent {A : GComplex k} (ε : GComplex.Hom A A)
    (hnil : ∀ ξ : A.H, ∃ n : ℕ, (ε.mapH ^ n) ξ = 0)
    (hcone : (GComplex.cone ε).Acyclic) : A.Acyclic := by
  have hinj : Function.Injective ε.mapH := (quasiIso_of_acyclic_cone ε hcone).1
  have hpow : ∀ n : ℕ, Function.Injective (ε.mapH ^ n) := fun n => by
    induction n with
    | zero => exact Function.injective_id
    | succ m ih =>
      intro x y hxy
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp] at hxy
      exact hinj (ih hxy)
  intro ξ
  obtain ⟨n, hn⟩ := hnil ξ
  exact hpow n (hn.trans (map_zero _).symm)

/-- For a chain endomorphism `ε` acting locally nilpotently on cohomology, `A` is acyclic if and
only if its reduction `cone ε` is acyclic (F l.2131–2152). -/
theorem acyclic_iff_cone_acyclic_of_locallyNilpotent {A : GComplex k} (ε : GComplex.Hom A A)
    (hnil : ∀ ξ : A.H, ∃ n : ℕ, (ε.mapH ^ n) ξ = 0) :
    A.Acyclic ↔ (GComplex.cone ε).Acyclic := by
  refine ⟨fun hA => (quasiIso_iff_acyclic_cone ε).mp ?_,
    acyclic_of_cone_acyclic_of_locallyNilpotent ε hnil⟩
  exact ⟨fun ξ₁ ξ₂ _ => (hA ξ₁).trans (hA ξ₂).symm,
    fun η => ⟨0, (map_zero _).trans (hA η).symm⟩⟩

private theorem mapH_pow_apply {A : GComplex k} (ε : GComplex.Hom A A) (n : ℕ)
    (x : A.V) (hx : A.d x = 0) :
    (ε.mapH ^ n) (A.cls x hx) =
      A.cls ((ε.f ^ n) x) (by
        induction n with
        | zero => exact hx
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp]
          exact ε.map_closed ih) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, GComplex.Hom.mapH_cls]
    exact GComplex.cls_congr A _ _ (by rw [pow_succ', mul_apply_eq_comp])

/-- Finite-order nilpotent Nakayama: if `ε ^ n = 0` on `A`, then `A` is acyclic if and only if
its reduction `cone ε` is acyclic (F l.2131–2152). -/
theorem acyclic_iff_cone_acyclic_of_nilpotent {A : GComplex k} (ε : GComplex.Hom A A)
    (n : ℕ) (hn : ε.f ^ n = 0) : A.Acyclic ↔ (GComplex.cone ε).Acyclic := by
  refine acyclic_iff_cone_acyclic_of_locallyNilpotent ε fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  refine ⟨n, ?_⟩
  rw [mapH_pow_apply ε n x hx]
  have h0 : (ε.f ^ n) x = 0 := by rw [hn]; rfl
  exact (GComplex.cls_eq_zero_iff_exists A _ _).mpr ⟨0, by rw [map_zero, h0]⟩

/-- The induced chain map `cone εA → cone εB` from a chain map `f : A → B` commuting with
endomorphisms `εA` and `εB` (F l.2131–2152). -/
def coneMap {A B : GComplex k} (εA : GComplex.Hom A A) (εB : GComplex.Hom B B)
    (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f) :
    GComplex.Hom (GComplex.cone εA) (GComplex.cone εB) where
  f := LinearMap.prodMap f.f f.f
  comm := LinearMap.ext fun ⟨a₁, a₂⟩ => by
    have hc : f.f (εA.f a₁) = εB.f (f.f a₁) := LinearMap.congr_fun hcomm a₁
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, GComplex.cone,
      LinearMap.coprod_apply, LinearMap.prod_apply, LinearMap.inr_apply]
    ext <;> simp [f.comm_apply, hc]
  deg_le h q := fun ⟨a₁, a₂⟩ ⟨h₁, h₂⟩ => ⟨f.deg_le (h + 1) q h₁, f.deg_le h q h₂⟩

/-- The induced chain endomorphism on `cone f` from commuting endomorphisms `εA` and `εB`
(F l.2131–2152). -/
def coneEndo {A B : GComplex k} (εA : GComplex.Hom A A) (εB : GComplex.Hom B B)
    (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f) :
    GComplex.Hom (GComplex.cone f) (GComplex.cone f) where
  f := LinearMap.prodMap εA.f εB.f
  comm := LinearMap.ext fun ⟨a, b⟩ => by
    have hc : εB.f (f.f a) = f.f (εA.f a) := (LinearMap.congr_fun hcomm a).symm
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, GComplex.cone,
      LinearMap.coprod_apply, LinearMap.prod_apply, LinearMap.inr_apply]
    ext <;> simp [εA.comm_apply, εB.comm_apply, hc]
  deg_le h q := fun ⟨a, b⟩ ⟨h₁, h₂⟩ => ⟨εA.deg_le (h + 1) q h₁, εB.deg_le h q h₂⟩

private def coneSwapFwd {A B : GComplex k} (εA : GComplex.Hom A A) (εB : GComplex.Hom B B)
    (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f) :
    GComplex.Hom (GComplex.cone (coneMap εA εB f hcomm))
      (GComplex.cone (coneEndo εA εB f hcomm)) where
  f :=
    { toFun := fun x => ((-x.1.1, x.2.1), (x.1.2, x.2.2))
      map_add' := fun _ _ => Prod.ext (Prod.ext (neg_add _ _) rfl) (Prod.ext rfl rfl)
      map_smul' := fun _ _ => Prod.ext (Prod.ext (smul_neg _ _).symm rfl) (Prod.ext rfl rfl) }
  comm := LinearMap.ext fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ => by
    simp [GComplex.cone, coneMap, coneEndo, add_comm, add_left_comm]
  deg_le h q := fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩ =>
    ⟨⟨neg_mem ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩

private def coneSwapBwd {A B : GComplex k} (εA : GComplex.Hom A A) (εB : GComplex.Hom B B)
    (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f) :
    GComplex.Hom (GComplex.cone (coneEndo εA εB f hcomm))
      (GComplex.cone (coneMap εA εB f hcomm)) where
  f :=
    { toFun := fun x => ((-x.1.1, x.2.1), (x.1.2, x.2.2))
      map_add' := fun _ _ => Prod.ext (Prod.ext (neg_add _ _) rfl) (Prod.ext rfl rfl)
      map_smul' := fun _ _ => Prod.ext (Prod.ext (smul_neg _ _).symm rfl) (Prod.ext rfl rfl) }
  comm := LinearMap.ext fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ => by
    simp [GComplex.cone, coneMap, coneEndo, add_comm, add_left_comm]
  deg_le h q := fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩ =>
    ⟨⟨neg_mem ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩

private theorem acyclic_of_hom_iso {X Y : GComplex k} (φ : GComplex.Hom X Y)
    (ψ : GComplex.Hom Y X) (hψφ : ∀ x, ψ.f (φ.f x) = x) (hφψ : ∀ y, φ.f (ψ.f y) = y) :
    X.Acyclic ↔ Y.Acyclic := by
  constructor
  · intro hX
    apply GComplex.acyclic_of_cycles_bound
    intro y hy
    obtain ⟨x, hx⟩ := hX.cycle_bounds (ψ.f y) (ψ.map_closed hy)
    exact ⟨φ.f x, by rw [← φ.comm_apply, hx, hφψ]⟩
  · intro hY
    apply GComplex.acyclic_of_cycles_bound
    intro x hx
    obtain ⟨y, hy⟩ := hY.cycle_bounds (φ.f x) (φ.map_closed hx)
    exact ⟨ψ.f y, by rw [← ψ.comm_apply, hy, hψφ]⟩

private theorem coneEndo_pow_apply {A B : GComplex k} (εA : GComplex.Hom A A)
    (εB : GComplex.Hom B B) (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f)
    (n : ℕ) (x : A.V × B.V) :
    ((coneEndo εA εB f hcomm).f ^ n) x = ((εA.f ^ n) x.1, (εB.f ^ n) x.2) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', pow_succ',
      mul_apply_eq_comp, mul_apply_eq_comp]
    rfl

/-- Cone detection of quasi-isomorphisms under finite-order nilpotent endomorphisms: if `εA ^ n = 0`
and `εB ^ n = 0` commute with `f : A → B`, then `f` is a quasi-isomorphism if and only if its
reduction `coneMap f : cone εA → cone εB` is a quasi-isomorphism (F l.2131–2152). -/
theorem quasiIso_iff_coneMap_quasiIso_of_nilpotent {A B : GComplex k}
    (εA : GComplex.Hom A A) (εB : GComplex.Hom B B)
    (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f)
    (n : ℕ) (hA : εA.f ^ n = 0) (hB : εB.f ^ n = 0) :
    f.QuasiIso ↔ (coneMap εA εB f hcomm).QuasiIso := by
  have hnil : (coneEndo εA εB f hcomm).f ^ n = 0 := by
    apply LinearMap.ext
    intro x
    rw [coneEndo_pow_apply, hA, hB]
    rfl
  have hswap :
      (GComplex.cone (coneMap εA εB f hcomm)).Acyclic ↔
        (GComplex.cone (coneEndo εA εB f hcomm)).Acyclic :=
    acyclic_of_hom_iso (coneSwapFwd εA εB f hcomm) (coneSwapBwd εA εB f hcomm)
      (fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ => by simp [coneSwapFwd, coneSwapBwd])
      (fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ => by simp [coneSwapFwd, coneSwapBwd])
  rw [quasiIso_iff_acyclic_cone f,
    acyclic_iff_cone_acyclic_of_nilpotent (coneEndo εA εB f hcomm) n hnil,
    ← hswap, ← quasiIso_iff_acyclic_cone]

/-- Cone detection of quasi-isomorphisms under locally nilpotent endomorphisms on chains: if every
element of `A` and `B` is killed by a power of `εA` resp. `εB`, then `f` is a quasi-isomorphism if
and only if `coneMap f : cone εA → cone εB` is a quasi-isomorphism (F l.2131–2152). -/
theorem quasiIso_iff_coneMap_quasiIso_of_locallyNilpotent {A B : GComplex k}
    (εA : GComplex.Hom A A) (εB : GComplex.Hom B B)
    (f : GComplex.Hom A B) (hcomm : f.f ∘ₗ εA.f = εB.f ∘ₗ f.f)
    (hA : ∀ a : A.V, ∃ n : ℕ, (εA.f ^ n) a = 0)
    (hB : ∀ b : B.V, ∃ n : ℕ, (εB.f ^ n) b = 0) :
    f.QuasiIso ↔ (coneMap εA εB f hcomm).QuasiIso := by
  have hnil : ∀ ξ : (GComplex.cone f).H, ∃ n : ℕ, ((coneEndo εA εB f hcomm).mapH ^ n) ξ = 0 := by
    intro ξ
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := GComplex.exists_cls ξ
    obtain ⟨m, hm⟩ := hA a
    obtain ⟨n, hn⟩ := hB b
    refine ⟨m + n, ?_⟩
    rw [mapH_pow_apply (coneEndo εA εB f hcomm) (m + n) (a, b) hab]
    have h0 : ((coneEndo εA εB f hcomm).f ^ (m + n)) (a, b) = 0 := by
      rw [coneEndo_pow_apply]
      refine Prod.ext ?_ ?_
      · change (εA.f ^ (m + n)) a = 0
        rw [add_comm m n, pow_add, mul_apply_eq_comp, hm, map_zero]
      · change (εB.f ^ (m + n)) b = 0
        rw [pow_add, mul_apply_eq_comp, hn, map_zero]
    exact (GComplex.cls_eq_zero_iff_exists _ _ _).mpr ⟨0, by rw [map_zero, h0]⟩
  have hswap :
      (GComplex.cone (coneMap εA εB f hcomm)).Acyclic ↔
        (GComplex.cone (coneEndo εA εB f hcomm)).Acyclic :=
    acyclic_of_hom_iso (coneSwapFwd εA εB f hcomm) (coneSwapBwd εA εB f hcomm)
      (fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ => by simp [coneSwapFwd, coneSwapBwd])
      (fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ => by simp [coneSwapFwd, coneSwapBwd])
  rw [quasiIso_iff_acyclic_cone f,
    acyclic_iff_cone_acyclic_of_locallyNilpotent (coneEndo εA εB f hcomm) hnil,
    ← hswap, ← quasiIso_iff_acyclic_cone]

open TensorProduct in
/-- Base change of a bigraded complex along localization away from `s : k` preserves acyclicity
(F l.2153–2171). -/
theorem tensor_localizationAway_acyclic (A : GComplex k) (s : k) (hA : A.Acyclic) :
    (A.tensor (GComplex.ofModule (k := k) (Localization.Away s))).Acyclic := by
  let S := Localization.Away s
  let e : LocalizedModule (Submonoid.powers s) A.V ≃ₗ[k] A.V ⊗[k] S :=
    ((LocalizedModule.equivTensorProduct (Submonoid.powers s) A.V).restrictScalars k).trans
      (TensorProduct.comm k S A.V)
  have he_mk : ∀ (x : A.V) (t : Submonoid.powers s),
      e (LocalizedModule.mk x t) = x ⊗ₜ[k] Localization.mk (1 : k) t := fun x t => by
    change TensorProduct.comm k S A.V
      (LocalizedModule.equivTensorProduct (Submonoid.powers s) A.V (LocalizedModule.mk x t)) = _
    rw [LocalizedModule.equivTensorProduct_apply_mk, TensorProduct.comm_tmul]
  apply GComplex.acyclic_of_cycles_bound
  intro z hz
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hsurj⟩ := IsLocalizedModule.surj (Submonoid.powers s)
    (LocalizedModule.mkLinearMap (Submonoid.powers s) A.V) (e.symm z)
  let sn : Submonoid.powers s := ⟨s ^ n, n, rfl⟩
  have hmk : e.symm z = LocalizedModule.mk a sn := by
    have hsmul : LocalizedModule.mk (s ^ n • a) sn =
        LocalizedModule.mk a (1 : Submonoid.powers s) := by
      rw [LocalizedModule.mk_eq]
      exact ⟨1, by simp [sn, Submonoid.smul_def]⟩
    have hunit : IsUnit (algebraMap k (Module.End k (LocalizedModule (Submonoid.powers s) A.V))
        (s ^ n)) :=
      IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers s) A.V) sn
    refine (Module.End.isUnit_iff _ |>.mp hunit).1 ?_
    change sn • e.symm z = s ^ n • LocalizedModule.mk a sn
    rw [hsurj]
    change LocalizedModule.mk a 1 = s ^ n • LocalizedModule.mk a sn
    rw [LocalizedModule.smul'_mk, hsmul]
  have hz_eq : z = a ⊗ₜ[k] Localization.mk (1 : k) sn := by
    rw [← e.apply_symm_apply z, hmk, he_mk]
  have hdz : A.d a ⊗ₜ[k] Localization.mk (1 : k) sn = 0 := by
    rw [hz_eq] at hz
    change A.d a ⊗ₜ[k] Localization.mk (1 : k) sn + A.sgn a ⊗ₜ[k] (0 : S) = 0 at hz
    rwa [tmul_zero, add_zero] at hz
  have hzero : LocalizedModule.mk (A.d a) sn = 0 :=
    e.injective (by rw [he_mk, map_zero, hdz])
  rw [← LocalizedModule.zero_mk (1 : Submonoid.powers s), LocalizedModule.mk_eq] at hzero
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := hzero
  have hda : A.d (s ^ m • a) = 0 := by
    rw [map_smul]
    simpa [Submonoid.smul_def] using hm
  obtain ⟨y, hy⟩ := hA.cycle_bounds (s ^ m • a) hda
  let snm : Submonoid.powers s := ⟨s ^ (n + m), n + m, rfl⟩
  refine ⟨y ⊗ₜ[k] Localization.mk (1 : k) snm, ?_⟩
  rw [hz_eq]
  change A.d y ⊗ₜ[k] Localization.mk (1 : k) snm +
      A.sgn y ⊗ₜ[k] (0 : S) = a ⊗ₜ[k] Localization.mk (1 : k) sn
  rw [tmul_zero, add_zero, hy, smul_tmul]
  congr 1
  rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [sn, snm, pow_add, mul_comm]⟩

open TensorProduct in
/-- Induced chain map on `(- ⊗ Localization.Away s)` for a chain map `f : A → B`. -/
def tensorLocalizationAwayMap {A B : GComplex k} (f : GComplex.Hom A B) (s : k) :
    GComplex.Hom (A.tensor (GComplex.ofModule (k := k) (Localization.Away s)))
      (B.tensor (GComplex.ofModule (k := k) (Localization.Away s))) where
  f := TensorProduct.map f.f
    (LinearMap.id : (GComplex.ofModule (k := k) (Localization.Away s)).V →ₗ[k] _)
  comm := TensorProduct.ext' fun a r => by
    change TensorProduct.map f.f LinearMap.id
        (A.d a ⊗ₜ[k] r + A.sgn a ⊗ₜ[k]
          (GComplex.ofModule (k := k) (Localization.Away s)).d r) =
      B.d (f.f a) ⊗ₜ[k] r + B.sgn (f.f a) ⊗ₜ[k]
        (GComplex.ofModule (k := k) (Localization.Away s)).d r
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.id_apply, f.comm_apply, f.sgn_apply]
  deg_le h q := GComplex.tensorDeg_le A _ fun a b x y hx hy => by
    change (TensorProduct.map f.f LinearMap.id) (x ⊗ₜ[k] y) ∈
      (B.tensor (GComplex.ofModule (k := k) (Localization.Away s))).deg h q
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    exact GComplex.tmul_mem_tensorDeg B _ (f.deg_le a b hx) hy (by ring) (by ring)

open TensorProduct in
/-- Base change along `Localization.Away s` preserves quasi-isomorphisms of bigraded complexes
(F l.2153–2171). -/
theorem tensor_localizationAway_quasiIso {A B : GComplex k} (f : GComplex.Hom A B) (s : k)
    (hf : f.QuasiIso) : (tensorLocalizationAwayMap f s).QuasiIso := by
  let S := Localization.Away s
  let pL : (A.V × B.V) ⊗[k] S ≃ₗ[k] (A.V ⊗[k] S) × (B.V ⊗[k] S) :=
    TensorProduct.prodLeft k k A.V B.V S
  let dT : (A.V × B.V) ⊗[k] S →ₗ[k] (A.V × B.V) ⊗[k] S :=
    ((GComplex.cone f).tensor (GComplex.ofModule (k := k) S)).d
  let dC : (A.V ⊗[k] S) × (B.V ⊗[k] S) →ₗ[k] (A.V ⊗[k] S) × (B.V ⊗[k] S) :=
    (GComplex.cone (tensorLocalizationAwayMap f s)).d
  have hd : ∀ z : (A.V × B.V) ⊗[k] S, pL (dT z) = dC (pL z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul ab r =>
      obtain ⟨a, b⟩ := ab
      have hlhs : dT ((a, b) ⊗ₜ[k] r) = ((-A.d a, f.f a + B.d b) : A.V × B.V) ⊗ₜ[k] r := by
        change ((GComplex.cone f).d (a, b) ⊗ₜ[k] r) +
            ((GComplex.cone f).sgn (a, b) ⊗ₜ[k] (0 : S)) = _
        rw [GComplex.cone_d_apply, tmul_zero, add_zero]
      have hrhs : dC (a ⊗ₜ[k] r, b ⊗ₜ[k] r) =
          ((-A.d a) ⊗ₜ[k] r, (f.f a + B.d b) ⊗ₜ[k] r) := by
        have hcone : dC (a ⊗ₜ[k] r, b ⊗ₜ[k] r) =
            (-(A.tensor (GComplex.ofModule (k := k) S)).d (a ⊗ₜ[k] r),
              (tensorLocalizationAwayMap f s).f (a ⊗ₜ[k] r) +
                (B.tensor (GComplex.ofModule (k := k) S)).d (b ⊗ₜ[k] r)) :=
          GComplex.cone_d_apply (tensorLocalizationAwayMap f s) (a ⊗ₜ[k] r) (b ⊗ₜ[k] r)
        rw [hcone]
        refine Prod.ext ?_ ?_
        · change -((A.d a ⊗ₜ[k] r) + (A.sgn a ⊗ₜ[k] (0 : S))) = (-A.d a) ⊗ₜ[k] r
          rw [tmul_zero, add_zero, TensorProduct.neg_tmul]
        · change (f.f a ⊗ₜ[k] r) + ((B.d b ⊗ₜ[k] r) + (B.sgn b ⊗ₜ[k] (0 : S))) =
            (f.f a + B.d b) ⊗ₜ[k] r
          rw [tmul_zero, add_zero, TensorProduct.add_tmul]
      rw [hlhs, TensorProduct.prodLeft_tmul, TensorProduct.prodLeft_tmul, hrhs]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  rw [quasiIso_iff_acyclic_cone]
  apply GComplex.acyclic_of_cycles_bound
  intro uv huv
  let uv' : (A.V ⊗[k] S) × (B.V ⊗[k] S) := uv
  have huv' : dC uv' = 0 := huv
  have hcyc : dT (pL.symm uv') = 0 := by
    apply pL.injective
    rw [hd, pL.apply_symm_apply, huv', map_zero]
  obtain ⟨w, hw⟩ := (tensor_localizationAway_acyclic (GComplex.cone f) s
    (GComplex.Hom.acyclic_cone f hf)).cycle_bounds (pL.symm uv') hcyc
  let w' : (A.V × B.V) ⊗[k] S := w
  have hw' : dT w' = pL.symm uv' := hw
  refine ⟨pL w', ?_⟩
  change dC (pL w') = uv'
  rw [← hd w', hw', pL.apply_symm_apply]

end GComplexReduction

/-! ### Section 2: Triangulated cone and thick-generation detection (F l.2131–2152) -/

section TriangulatedReduction

universe u v

section AbstractTriangulated

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

/-- In a triangulated category, an endomorphism lies in the Verdier class of a thick subcategory
`Q` if and only if any positive power of it does (F l.2131–2152). -/
theorem trW_pow_iff (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    {X : D} (t : End X) {n : ℕ} (hn : 0 < n) :
    Q.trW (t.asHom) ↔ Q.trW ((t ^ n).asHom) := by
  constructor
  · intro ht
    induction n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ m ih =>
      rcases m with _ | m
      · simpa using ht
      · have hcomp := Q.trW.comp_mem _ _ ht (ih (Nat.succ_pos m))
        rw [pow_succ, End.mul_asHom]
        exact hcomp
  · intro htn
    rw [ExoticS4.Strict.LowerWidth.trW_iff_quotient_isIso] at htn ⊢
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have hmul : Q.trW.Q.map (t ^ (m + 1)).asHom =
        Q.trW.Q.map t.asHom ≫ Q.trW.Q.map (t ^ m).asHom := by
      rw [pow_succ, End.mul_asHom, Functor.map_comp]
    have hmul' : Q.trW.Q.map (t ^ (m + 1)).asHom =
        Q.trW.Q.map (t ^ m).asHom ≫ Q.trW.Q.map t.asHom := by
      rw [pow_succ', End.mul_asHom, Functor.map_comp]
    let u := inv (Q.trW.Q.map (t ^ (m + 1)).asHom)
    refine ⟨⟨Q.trW.Q.map (t ^ m).asHom ≫ u, ?_, ?_⟩⟩
    · rw [← Category.assoc, ← hmul]
      exact IsIso.hom_inv_id _
    · have hu : Q.trW.Q.map t.asHom ≫ u = u ≫ Q.trW.Q.map t.asHom := by
        calc Q.trW.Q.map t.asHom ≫ u
            = (u ≫ Q.trW.Q.map (t ^ (m + 1)).asHom) ≫ Q.trW.Q.map t.asHom ≫ u := by
              rw [IsIso.inv_hom_id, Category.id_comp]
          _ = u ≫ (Q.trW.Q.map t.asHom ≫ Q.trW.Q.map (t ^ m).asHom) ≫ Q.trW.Q.map t.asHom ≫ u := by
              rw [hmul, Category.assoc]
          _ = u ≫ Q.trW.Q.map t.asHom ≫ (Q.trW.Q.map (t ^ m).asHom ≫ Q.trW.Q.map t.asHom) ≫ u := by
              simp only [Category.assoc]
          _ = u ≫ Q.trW.Q.map t.asHom := by
              rw [← hmul', IsIso.hom_inv_id, Category.comp_id]
      rw [Category.assoc, ← hu, ← Category.assoc, ← hmul']
      exact IsIso.hom_inv_id _

/-- Nilpotent thick-generation detection: if an endomorphism `t : End X` satisfies `t ^ n = 0`,
then `X` belongs to a thick subcategory `Q` if and only if the cone of `t` belongs to `Q`
(F l.2131–2152). -/
theorem mem_iff_trW_of_nilpotent (Q : ObjectProperty D) [Q.IsTriangulated]
    [Q.IsStableUnderRetracts] {X : D} (t : End X) (n : ℕ) (ht : t ^ n = 0) :
    Q X ↔ Q.trW t.asHom := by
  constructor
  · intro hX
    rw [ExoticS4.Strict.LowerWidth.trW_iff_quotient_isIso]
    exact (ExoticS4.Strict.LowerWidth.quotient_zero_of_mem Q hX).isIso
      (ExoticS4.Strict.LowerWidth.quotient_zero_of_mem Q hX) _
  · intro htr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hid : (𝟙 X : X ⟶ X) = 0 := by
        have h1 : (1 : End X).asHom = (0 : End X).asHom := congrArg End.asHom (by simpa using ht)
        exact h1
      have hzero : IsZero (Q.trW.Q.obj X) := by
        rw [IsZero.iff_id_eq_zero]
        calc 𝟙 (Q.trW.Q.obj X) = Q.trW.Q.map (𝟙 X) := (Q.trW.Q.map_id X).symm
          _ = Q.trW.Q.map 0 := congrArg Q.trW.Q.map hid
          _ = 0 := Functor.map_zero _ _ _
      exact ExoticS4.Strict.LowerWidth.mem_of_quotient_zero Q X hzero
    · have htn : Q.trW (t ^ n).asHom := (trW_pow_iff Q t hn).mp htr
      rw [ht] at htn
      have hiso : IsIso (Q.trW.Q.map (0 : X ⟶ X)) :=
        (ExoticS4.Strict.LowerWidth.trW_iff_quotient_isIso Q (0 : X ⟶ X)).mp htn
      rw [Functor.map_zero] at hiso
      have hzero : IsZero (Q.trW.Q.obj X) := by
        rw [IsZero.iff_id_eq_zero]
        have h1 := IsIso.hom_inv_id (0 : Q.trW.Q.obj X ⟶ Q.trW.Q.obj X)
        rw [Limits.zero_comp] at h1
        exact h1.symm
      exact ExoticS4.Strict.LowerWidth.mem_of_quotient_zero Q X hzero

end AbstractTriangulated

section DerivedCollision

variable {S : Type u} [CommRing S] [HasDerivedCategory.{v} (ModuleCat.{u} S[X])]
  {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Canonical `R[X]`-algebra reduction `CollisionQuotient p →ₐ[R[X]] CollisionQuotient q` whenever
`q ∣ p` (F l.2131–2158). -/
def collisionReduceAlg {R : Type*} [CommRing R] {p q : R[X]} (h : q ∣ p) :
    CollisionQuotient p →ₐ[R[X]] CollisionQuotient q :=
  Ideal.Quotient.factorₐ R[X] (Ideal.span_singleton_le_span_singleton.mpr h)

@[simp]
theorem collisionReduceAlg_mk {R : Type*} [CommRing R] {p q : R[X]} (h : q ∣ p) (f : R[X]) :
    collisionReduceAlg h (Ideal.Quotient.mk (R[X] ∙ p) f) = Ideal.Quotient.mk (R[X] ∙ q) f := rfl

/-- An exact comparison that is invertible on the reduced fibre `collisionFibre p` (for monic `p`)
is invertible at every finite order `collisionFibre (p ^ n)` (F l.2131–2152). -/
theorem collision_pow_isIso
    {F G : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    {p : S[X]} (hp : p.Monic) (h : IsIso (η.app (collisionFibre p))) (n : ℕ) :
    IsIso (η.app (collisionFibre (p ^ n))) := by
  induction n with
  | zero =>
    rw [pow_zero]
    have hzero : IsZero (collisionFibre (1 : S[X])) :=
      (DerivedCategory.singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_iff_subsingleton.mpr
        (Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_one (α := S[X]))))
    exact (F.map_isZero hzero).isIso (G.map_isZero hzero) _
  | succ m ih =>
    rw [pow_succ']
    exact collision_product_isIso η hp ih h

/-- An exact comparison invertible on each monic factor in a list (allowing repeated factors) is
invertible on the quotient by their product (F l.2131–2152). -/
theorem collision_monic_list_isIso
    {F G : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (ps : List S[X]) (hmonic : ∀ p ∈ ps, p.Monic)
    (h : ∀ p ∈ ps, IsIso (η.app (collisionFibre p))) :
    IsIso (η.app (collisionFibre ps.prod)) := by
  induction ps with
  | nil =>
    rw [List.prod_nil]
    have hzero : IsZero (collisionFibre (1 : S[X])) :=
      (DerivedCategory.singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_iff_subsingleton.mpr
        (Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_one (α := S[X]))))
    exact (F.map_isZero hzero).isIso (G.map_isZero hzero) _
  | cons p qs ih =>
    exact collision_product_isIso η (hmonic p List.mem_cons_self)
      (ih (fun q hq => hmonic q (List.mem_cons_of_mem _ hq))
        (fun q hq => h q (List.mem_cons_of_mem _ hq)))
      (h p List.mem_cons_self)

/-- Zero-object / acyclicity detection along a monic product layer (F l.2131–2152). -/
theorem collision_product_isZero
    (F : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {w p : S[X]} (hw : w.Monic)
    (hp : IsZero (F.obj (collisionFibre p))) (hw0 : IsZero (F.obj (collisionFibre w))) :
    IsZero (F.obj (collisionFibre (w * p))) := by
  let seq := collisionLayer_shortExact hw p
  have hT := F.map_distinguished _ seq.singleTriangle_distinguished
  have hiso : IsIso (F.mapTriangle.obj seq.singleTriangle).mor₁ :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).mp hw0
  exact hp.of_iso (asIso (F.mapTriangle.obj seq.singleTriangle).mor₁).symm

/-- Acyclicity detection at every finite order: if a triangulated functor vanishes on the reduced
fibre `collisionFibre p` (for monic `p`), it vanishes on `collisionFibre (p ^ n)` for all `n`
(F l.2131–2152). -/
theorem collision_pow_isZero
    (F : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {p : S[X]} (hp : p.Monic) (h : IsZero (F.obj (collisionFibre p))) (n : ℕ) :
    IsZero (F.obj (collisionFibre (p ^ n))) := by
  induction n with
  | zero =>
    rw [pow_zero]
    have hzero : IsZero (collisionFibre (1 : S[X])) :=
      (DerivedCategory.singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_iff_subsingleton.mpr
        (Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_one (α := S[X]))))
    exact F.map_isZero hzero
  | succ m ih =>
    rw [pow_succ']
    exact collision_product_isZero F hp ih h

/-- Thick-subcategory extension across a monic layer (F l.2131–2152). -/
theorem collision_product_mem_triangulated
    (F : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    {w p : S[X]} (hw : w.Monic)
    (hp : Q (F.obj (collisionFibre p))) (hwQ : Q (F.obj (collisionFibre w))) :
    Q (F.obj (collisionFibre (w * p))) := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := Q.ext_of_isTriangulatedClosed₂' _
    (F.map_distinguished _ (collisionLayer_shortExact hw p).singleTriangle_distinguished) hp hwQ
  exact Q.prop_of_iso e.symm hY

/-- Generation / thick-closure detection at every finite order: if a collection of generators `P`
generates the reduced fibre `F (collisionFibre p)` in `thick P` (for monic `p`), then `P` generates
`F (collisionFibre (p ^ n))` for every `n : ℕ` (F l.2131–2152). -/
theorem collision_pow_mem_thick [IsTriangulated D]
    (F : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty D) {p : S[X]} (hp : p.Monic)
    (h : ExoticS4.Strict.LowerWidth.thick P (F.obj (collisionFibre p))) (n : ℕ) :
    ExoticS4.Strict.LowerWidth.thick P (F.obj (collisionFibre (p ^ n))) := by
  induction n with
  | zero =>
    rw [pow_zero]
    have hzero : IsZero (collisionFibre (1 : S[X])) :=
      (DerivedCategory.singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_iff_subsingleton.mpr
        (Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_one (α := S[X]))))
    exact (ExoticS4.Strict.LowerWidth.thick P).prop_of_isZero (F.map_isZero hzero)
  | succ m ih =>
    rw [pow_succ']
    exact collision_product_mem_triangulated F (ExoticS4.Strict.LowerWidth.thick P) hp ih h

/-- Generation / thick-closure detection for any finite list of monic collision factors (allowing
repeated centers) (F l.2131–2152). -/
theorem collision_monic_list_mem_thick [IsTriangulated D]
    (F : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty D) (ps : List S[X]) (hmonic : ∀ p ∈ ps, p.Monic)
    (h : ∀ p ∈ ps, ExoticS4.Strict.LowerWidth.thick P (F.obj (collisionFibre p))) :
    ExoticS4.Strict.LowerWidth.thick P (F.obj (collisionFibre ps.prod)) := by
  induction ps with
  | nil =>
    rw [List.prod_nil]
    have hzero : IsZero (collisionFibre (1 : S[X])) :=
      (DerivedCategory.singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_iff_subsingleton.mpr
        (Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_one (α := S[X]))))
    exact (ExoticS4.Strict.LowerWidth.thick P).prop_of_isZero (F.map_isZero hzero)
  | cons p qs ih =>
    exact collision_product_mem_triangulated F (ExoticS4.Strict.LowerWidth.thick P)
      (hmonic p List.mem_cons_self)
      (ih (fun q hq => hmonic q (List.mem_cons_of_mem _ hq))
        (fun q hq => h q (List.mem_cons_of_mem _ hq)))
      (h p List.mem_cons_self)

/-- Cone detection in Verdier quotients at every finite order: if the cone of
`η.app (collisionFibre p)` lies in `thick P` (for monic `p`), then the cone of
`η.app (collisionFibre (p ^ n))` lies in `thick P` for every `n : ℕ` (F l.2131–2152). -/
theorem collision_pow_trW [IsTriangulated D]
    {F G : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (P : ObjectProperty D) {p : S[X]} (hp : p.Monic)
    (h : (ExoticS4.Strict.LowerWidth.thick P).trW (η.app (collisionFibre p))) (n : ℕ) :
    (ExoticS4.Strict.LowerWidth.thick P).trW (η.app (collisionFibre (p ^ n))) := by
  let Q := (ExoticS4.Strict.LowerWidth.thick P).trW.Q
  have hred : IsIso ((Functor.whiskerRight η Q).app (collisionFibre p)) :=
    (ExoticS4.Strict.LowerWidth.trW_iff_quotient_isIso _ _).mp h
  have hpow := collision_pow_isIso (Functor.whiskerRight η Q) hp hred n
  exact (ExoticS4.Strict.LowerWidth.trW_iff_quotient_isIso _ _).mpr hpow

omit [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- Naturality of finite-order inverse recovery along arbitrary divisibility reductions `q ∣ p`
(in particular `p ^ m ∣ p ^ n` and `w ∣ w * q`) (F l.2139–2155). -/
theorem collision_recover_dvd
    {F G : DerivedCategory (ModuleCat.{u} S[X]) ⥤ D} (η : F ⟶ G)
    {p q : S[X]} (hdvd : q ∣ p)
    [IsIso (η.app (collisionFibre p))] [IsIso (η.app (collisionFibre q))] :
    let reduce := (DerivedCategory.singleFunctor _ 0).map
      (ModuleCat.ofHom (collisionReduceAlg hdvd).toLinearMap)
    G.map reduce ≫ inv (η.app (collisionFibre q)) =
      inv (η.app (collisionFibre p)) ≫ F.map reduce := by
  exact (IsIso.comp_inv_eq _).mpr (by simp [η.naturality])

end DerivedCollision

end TriangulatedReduction

end ExoticS4.SweepAlgebra
