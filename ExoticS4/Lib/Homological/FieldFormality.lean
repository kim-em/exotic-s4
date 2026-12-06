/-
Split bigraded formality over a field (F l.1334–1354).
-/
module

public import ExoticS4.Lib.Homological.Acyclic
public import ExoticS4.Lib.Homological.DeformationRetract

/-!
# Splitting a comparison with a zero-differential model

After a Hom comparison has computed cohomology as a degree-zero model, a
homogeneous chain contraction can be chosen over the base field. This only
uses the comparison map and its effect on cohomology.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

open Classical in
/-- Extract the component of a linear map with the indicated bidegree
(F l.1337–1345). -/
def homogeneousPart (f : A.V →ₗ[k] B.V) (r s : ℤ) : A.V →ₗ[k] B.V :=
  (DirectSum.toModule k (ℤ × ℤ) B.V fun p =>
    B.proj (p.1 + r, p.2 + s) ∘ₗ f ∘ₗ (A.deg p.1 p.2).subtype) ∘ₗ A.decomp.symm.toLinearMap

theorem homogeneousPart_apply (f : A.V →ₗ[k] B.V) (r s : ℤ)
    {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    homogeneousPart f r s x = B.proj (h + r, q + s) (f x) := by
  classical
  simp only [homogeneousPart, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    A.decomp_symm_of_mem (h, q) hx]
  erw [DirectSum.toModule_lof]
  rfl

theorem homogeneousPart_mem (f : A.V →ₗ[k] B.V) (r s : ℤ)
    {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    homogeneousPart f r s x ∈ B.deg (h + r) (q + s) :=
  (homogeneousPart_apply f r s hx).symm ▸ B.proj_mem (h + r, q + s) (f x)

private theorem homogeneousPart_contract (p : Hom A B) (i : Hom B A)
    (g : A.V →ₗ[k] A.V) (hg : ∀ x, A.d (g x) + g (A.d x) = x - i.f (p.f x)) :
    ∀ x, A.d (homogeneousPart g (-1) 0 x) + homogeneousPart g (-1) 0 (A.d x) =
      x - i.f (p.f x) := by
  suffices he : A.d ∘ₗ homogeneousPart g (-1) 0 + homogeneousPart g (-1) 0 ∘ₗ A.d =
      LinearMap.id - i.f ∘ₗ p.f from LinearMap.congr_fun he
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [homogeneousPart_apply g (-1) 0 hx, homogeneousPart_apply g (-1) 0 (A.d_deg h q x hx),
    A.d_proj_shift]
  simp only [add_zero]
  rw [show h + -1 + 1 = h by omega, show h + 1 + -1 = h by omega, ← map_add, hg]
  exact A.proj_of_mem (h, q) (sub_mem hx (i.map_mem_deg (p.map_mem_deg hx)))

section Field

variable {K : Type} [Field K] {X M : GComplex K}

private theorem cycle_proj_zero_mem_boundaries (p : Hom X M) (hp : p.QuasiIso)
    {x : X.V} (hclosed : X.d x = 0) (hzero : p.f x = 0) : x ∈ X.coboundaries := by
  have he : p.mapH (X.cls x hclosed) = 0 := by
    rw [p.mapH_cls]
    exact (M.cls_eq_zero_iff_exists _ _).2 ⟨0, by rw [hzero, map_zero]⟩
  exact (X.cls_eq_zero_iff_exists _ hclosed).1 (hp.1 (he.trans (map_zero p.mapH).symm))

private theorem cycle_proj_surjective (p : Hom X M) (hp : p.QuasiIso) (hd : M.d = 0) :
    Function.Surjective (p.f ∘ₗ X.cocycles.subtype) := by
  intro b
  have hb : M.d b = 0 := by rw [hd, LinearMap.zero_apply]
  obtain ⟨ξ, hξ⟩ := hp.2 (M.cls b hb)
  obtain ⟨x, hclosed, rfl⟩ := X.exists_cls ξ
  rw [p.mapH_cls] at hξ
  simp only [cls, Submodule.Quotient.eq] at hξ
  obtain ⟨w, hw⟩ : ∃ w, M.d w = p.f x - b := hξ
  rw [hd, LinearMap.zero_apply] at hw
  exact ⟨⟨x, hclosed⟩, sub_eq_zero.mp hw.symm⟩

private def splitQuasiIso (p : Hom X M) (i : Hom M X) (hp : p.QuasiIso) (hd : M.d = 0)
    (hpi' : ∀ x, p.f (i.f x) = x) : DeformationRetract X M := by
  have hid' (x : M.V) : X.d (i.f x) = 0 := by
    rw [← i.comm_apply, hd, LinearMap.zero_apply, map_zero]
  let dB : X.V →ₗ[K] X.coboundaries := X.d.rangeRestrict
  have hs' := dB.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr X.d.surjective_rangeRestrict)
  let s := hs'.choose - i.f ∘ₗ p.f ∘ₗ hs'.choose
  have hds (y : X.coboundaries) : X.d (s y) = y := by
    change X.d (hs'.choose y - i.f (p.f (hs'.choose y))) = y
    rw [map_sub, hid', sub_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs'.choose_spec y)
  have hps (y : X.coboundaries) : p.f (s y) = 0 := by
    change p.f (hs'.choose y - i.f (p.f (hs'.choose y))) = 0
    rw [map_sub, hpi', sub_self]
  have hpd (x : X.V) : p.f (X.d x) = 0 := by
    rw [p.comm_apply, hd, LinearMap.zero_apply]
  let b₀ : X.V →ₗ[K] X.V := LinearMap.id - s ∘ₗ dB - i.f ∘ₗ p.f
  let b : X.V →ₗ[K] X.coboundaries := b₀.codRestrict _ fun x => by
    apply cycle_proj_zero_mem_boundaries p hp
    · change X.d (x - s (dB x) - i.f (p.f x)) = 0
      rw [map_sub, map_sub, hds, hid', sub_zero]
      exact sub_self _
    · change p.f (x - s (dB x) - i.f (p.f x)) = 0
      rw [map_sub, map_sub, hps, hpi', sub_zero, sub_self]
  have hbd (x : X.V) : b (X.d x) = dB x := by
    apply Subtype.ext
    change X.d x - s (dB (X.d x)) - i.f (p.f (X.d x)) = X.d x
    rw [show dB (X.d x) = 0 from Subtype.ext (X.d_d x), hpd, map_zero, map_zero, sub_zero, sub_zero]
  have hcontract (x : X.V) : X.d ((s ∘ₗ b) x) + (s ∘ₗ b) (X.d x) = x - i.f (p.f x) := by
    change X.d (s (b x)) + s (b (X.d x)) = _
    rw [hds, hbd]
    change x - s (dB x) - i.f (p.f x) + s (dB x) = _
    abel
  exact
    { project := p
      embed := i
      homotopy := homogeneousPart (s ∘ₗ b) (-1) 0
      homotopy_deg := fun hx => by
        simpa only [sub_eq_add_neg, add_zero] using homogeneousPart_mem (s ∘ₗ b) (-1) 0 hx
      project_include := hpi'
      contract := homogeneousPart_contract p i (s ∘ₗ b) hcontract }


/-- A bigraded quasi-isomorphism to a zero-differential model over a field
is a bigraded deformation retract. In particular, a Hom comparison after
common-braid cancellation suffices as the coefficient input for the
end (F l.1334–1354). -/
def DeformationRetract.ofQuasiIso (p : Hom X M) (hp : p.QuasiIso) (hd : M.d = 0) :
    DeformationRetract X M := by
  let pZ := p.f ∘ₗ X.cocycles.subtype
  have hs := pZ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cycle_proj_surjective p hp hd))
  let i₀ := X.cocycles.subtype ∘ₗ hs.choose
  have hi₀ (x : M.V) : p.f (i₀ x) = x := LinearMap.congr_fun hs.choose_spec x
  have hi₀d (x : M.V) : X.d (i₀ x) = 0 := (hs.choose x).property
  let iF := homogeneousPart i₀ 0 0
  have hpi : p.f ∘ₗ iF = LinearMap.id := by
    refine M.hom_ext fun h q x hx => ?_
    change p.f (homogeneousPart i₀ 0 0 x) = x
    rw [homogeneousPart_apply i₀ 0 0 hx, add_zero, add_zero, p.proj_apply, hi₀,
      M.proj_of_mem (h, q) hx]
  have hid : X.d ∘ₗ iF = 0 := by
    refine M.hom_ext fun h q x hx => ?_
    change X.d (homogeneousPart i₀ 0 0 x) = 0
    rw [homogeneousPart_apply i₀ 0 0 hx, X.d_proj_shift, hi₀d, map_zero]
  let i : Hom M X :=
    { f := iF
      comm := by rw [hd, LinearMap.comp_zero, hid]
      deg_le := fun h q x hx => by
        change homogeneousPart i₀ 0 0 x ∈ X.deg h q
        simpa only [add_zero] using homogeneousPart_mem i₀ 0 0 hx }
  exact splitQuasiIso p i hp hd (LinearMap.congr_fun hpi)

private def zeroClass (M : GComplex K) (hd : M.d = 0) : M.V ≃ₗ[K] M.H := by
  let f : M.V →ₗ[K] M.H := (Submodule.mkQ _).comp
    ((LinearMap.id : M.V →ₗ[K] M.V).codRestrict M.cocycles (fun y => by
      change M.d y = 0
      rw [hd, LinearMap.zero_apply]))
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · apply (LinearMap.ker_eq_bot).1
    apply eq_bot_iff.mpr
    intro x hx
    have hclosed : M.d x = 0 := by rw [hd, LinearMap.zero_apply]
    obtain ⟨y, hy⟩ := (M.cls_eq_zero_iff_exists x hclosed).1 hx
    rw [hd, LinearMap.zero_apply] at hy
    exact (Submodule.mem_bot K).2 hy.symm
  · intro ξ
    obtain ⟨x, hx, rfl⟩ := M.exists_cls ξ
    exact ⟨x, rfl⟩

/-- A comparison from a zero-differential model also gives the split
formality data, with that comparison as the embedding (F l.1334–1354). -/
def DeformationRetract.ofQuasiIsoFromZero (i : Hom M X) (hi : i.QuasiIso) (hd : M.d = 0) :
    DeformationRetract X M := by
  let e := zeroClass M hd
  let j := LinearEquiv.ofBijective i.mapH hi
  let dB := X.d.rangeRestrict
  have hs := dB.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr X.d.surjective_rangeRestrict)
  let π : X.V →ₗ[K] X.cocycles := (LinearMap.id - hs.choose ∘ₗ dB).codRestrict
    X.cocycles (fun x => by
      change X.d (x - hs.choose (dB x)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hs.choose_spec (dB x))).symm)
  have hπ {x : X.V} (hx : X.d x = 0) : π x = ⟨x, hx⟩ := by
    apply Subtype.ext
    change x - hs.choose (dB x) = x
    rw [show dB x = 0 from Subtype.ext hx, map_zero, sub_zero]
  let p₀ : X.V →ₗ[K] M.V :=
    e.symm.toLinearMap ∘ₗ j.symm.toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ π
  have hpi₀ (y : M.V) : p₀ (i.f y) = y := by
    have hy : M.d y = 0 := by rw [hd, LinearMap.zero_apply]
    have he : (Submodule.mkQ (p := X.coboundaries.comap X.cocycles.subtype))
        (π (i.f y)) = i.mapH (M.cls y hy) := by
      rw [hπ (i.map_closed hy), i.mapH_cls]
      rfl
    change e.symm (j.symm ((Submodule.mkQ _) (π (i.f y)))) = y
    rw [he, show i.mapH (M.cls y hy) = j (e y) from rfl,
      j.symm_apply_apply, e.symm_apply_apply]
  have hp₀d (x : X.V) : p₀ (X.d x) = 0 := by
    have he : (Submodule.mkQ (p := X.coboundaries.comap X.cocycles.subtype))
        (π (X.d x)) = 0 := by
      rw [hπ (X.d_d x)]
      exact (X.cls_eq_zero_iff_exists (X.d x) (X.d_d x)).2 ⟨x, rfl⟩
    change e.symm (j.symm ((Submodule.mkQ _) (π (X.d x)))) = 0
    rw [he, map_zero, map_zero]
  let pF := homogeneousPart p₀ 0 0
  let p : Hom X M :=
    { f := pF
      comm := by
        rw [hd, LinearMap.zero_comp]
        refine X.hom_ext fun h q x hx => ?_
        change homogeneousPart p₀ 0 0 (X.d x) = 0
        rw [homogeneousPart_apply p₀ 0 0 (X.d_deg h q x hx), hp₀d, map_zero]
      deg_le := fun h q x hx => by
        change homogeneousPart p₀ 0 0 x ∈ M.deg h q
        simpa only [add_zero] using homogeneousPart_mem p₀ 0 0 hx }
  have hpi : p.f ∘ₗ i.f = LinearMap.id := by
    refine M.hom_ext fun h q y hy => ?_
    change homogeneousPart p₀ 0 0 (i.f y) = y
    rw [homogeneousPart_apply p₀ 0 0 (i.map_mem_deg hy), hpi₀, add_zero, add_zero,
      M.proj_of_mem (h, q) hy]
  have hh (ξ : M.H) : p.mapH (i.mapH ξ) = ξ := by
    rw [← Hom.mapH_comp]
    exact (Hom.mapH_congr (ψ := Hom.id M) (LinearMap.congr_fun hpi) ξ).trans (Hom.mapH_id M ξ)
  have hp : p.QuasiIso := by
    refine ⟨?_, Function.RightInverse.surjective hh⟩
    intro u v h
    obtain ⟨u', rfl⟩ := hi.2 u
    obtain ⟨v', rfl⟩ := hi.2 v
    apply congrArg i.mapH
    simpa only [hh] using h
  exact splitQuasiIso p i hp hd (LinearMap.congr_fun hpi)

/-- The split comparison to a model retains the specified projection
(F l.1334–1354). -/
@[simp] theorem DeformationRetract.ofQuasiIso_project
    (p : Hom X M) (hp : p.QuasiIso) (hd : M.d = 0) :
    (DeformationRetract.ofQuasiIso p hp hd).project = p := by
  unfold DeformationRetract.ofQuasiIso splitQuasiIso
  rfl

/-- The split comparison from a model retains the specified embedding
(F l.1334–1354). -/
@[simp] theorem DeformationRetract.ofQuasiIsoFromZero_embed
    (i : Hom M X) (hi : i.QuasiIso) (hd : M.d = 0) :
    (DeformationRetract.ofQuasiIsoFromZero i hi hd).embed = i := by
  unfold DeformationRetract.ofQuasiIsoFromZero splitQuasiIso
  rfl

end Field
end ExoticS4.GComplex
