/-
Diffeomorphism invariance of the skein lasagna module.
-/
module

public import ExoticS4.Lib.Lasagna.Skein
public import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Diffeomorphism invariance of the skein lasagna module

An orientation-preserving diffeomorphism `φ : W ≃ₘ W'` pushes lasagna fillings of `W` forward to
lasagna fillings of `W'` (`Filling.map`): the ball charts are composed with `φ`, the surface is
its image, and the links and labels do not change, since the link of an input ball is read in its
chart. The push-forward respects isotopy (the diffeotopy is conjugated by `φ`), ball substitution
and multilinearity, so it induces a linear equivalence of skein lasagna modules
(`Skein.mapEquiv`). This is the invariance of `S₀(W; L)` under diffeomorphisms of pairs, which
MWW use implicitly ("an invariant of smooth oriented 4-manifolds", l.1731).

The boundary condition of the target is any germ `c'` which agrees with the push-forward of `c`
outside a compact set (`SurfaceData.IsMapOf`). For closed manifolds this is no condition
(`Skein.mapEquivOfCompact`).
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff Topology
open Metric Set Filter TauCeti.Manifold.Orientation

section Topology

variable {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']

/-- Transport an eventual property near a set along a homeomorphism. -/
theorem eventually_nhdsSet_image_symm (φ : W ≃ₜ W') {s : Set W} {p : W → Prop}
    (h : ∀ᶠ x in 𝓝ˢ s, p x) : ∀ᶠ x' in 𝓝ˢ (φ '' s), p (φ.symm x') := by
  rw [eventually_nhdsSet_iff_forall] at h ⊢
  rintro _ ⟨x, hx, rfl⟩
  have := h x hx
  rw [← φ.symm_apply_apply x] at this
  exact φ.symm.continuous.continuousAt.eventually this

/-- Transport an eventual property at infinity along a homeomorphism. -/
theorem eventually_cocompact_symm (φ : W ≃ₜ W') {p : W → Prop}
    (h : ∀ᶠ x in cocompact W, p x) : ∀ᶠ x' in cocompact W', p (φ.symm x') :=
  φ.symm.isClosedEmbedding.tendsto_cocompact.eventually h

@[simp] theorem SurfaceData.mem_map_carrier {W W' : Type} (S : SurfaceData W) (φ : W ≃ W')
    (x' : W') : x' ∈ (S.map φ).carrier ↔ φ.symm x' ∈ S.carrier := by
  simp only [SurfaceData.map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · exact fun h => ⟨_, h, by simp⟩

@[simp] theorem SurfaceData.map_f {W W' : Type} (S : SurfaceData W) (φ : W ≃ W') (x' : W') :
    (S.map φ).f x' = S.f (φ.symm x') := rfl

/-- The germ `c'` on `W'` is, outside a compact set, the push-forward of the germ `c` on `W`
along `φ`. -/
def SurfaceData.IsMapOf (c' : SurfaceData W') (φ : W ≃ W') (c : SurfaceData W) : Prop :=
  ∀ᶠ x' in cocompact W', c'.f x' = c.f (φ.symm x') ∧ (x' ∈ c'.carrier ↔ φ.symm x' ∈ c.carrier)

omit [TopologicalSpace W] in
theorem SurfaceData.isMapOf_map (c : SurfaceData W) (φ : W ≃ W') : (c.map φ).IsMapOf φ c :=
  Eventually.of_forall fun x' => ⟨rfl, c.mem_map_carrier φ x'⟩

omit [TopologicalSpace W] in
theorem SurfaceData.isMapOf_of_compact [CompactSpace W'] (c' : SurfaceData W') (φ : W ≃ W')
    (c : SurfaceData W) : c'.IsMapOf φ c := by
  simp [SurfaceData.IsMapOf]

theorem SurfaceData.IsMapOf.symm {c' : SurfaceData W'} {φ : W ≃ₜ W'} {c : SurfaceData W}
    (h : c'.IsMapOf φ.toEquiv c) : c.IsMapOf φ.symm.toEquiv c' := by
  have := eventually_cocompact_symm φ.symm h
  refine this.mono fun x hx => ?_
  simpa [eq_comm, iff_comm] using hx

end Topology

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {W' : Type} [TopologicalSpace W'] [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)}

/-- Composing a ball chart with an orientation-preserving diffeomorphism gives a ball chart. -/
theorem IsBallChart.comp_diffeomorph {β : E4 → W} (h : IsBallChart o β)
    (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W') (hφ : ∀ x, IsOrientationPreservingAt o o' φ x) :
    IsBallChart o' (φ ∘ β) := by
  obtain ⟨U, hU, hBU, hinj, h⟩ := h
  exact ⟨U, hU, hBU, φ.injective.comp_injOn hinj, fun y hy =>
    ⟨(h y hy).1.comp (hg := φ.isLocalDiffeomorph (β y)), (hφ (β y)).comp (h y hy).2⟩⟩

omit [IsManifold (𝓡 4) ∞ W] [IsManifold (𝓡 4) ∞ W'] in
/-- The image of a framed surface under a diffeomorphism is a framed surface. -/
theorem IsFramedSurface.map {S : SurfaceData W} {hole : Set W} (h : IsFramedSurface S hole)
    (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W') : IsFramedSurface (S.map φ.toEquiv) (φ '' hole) where
  isClosed := φ.toHomeomorph.isClosed_image.2 h.isClosed
  disjoint := (disjoint_image_iff φ.injective).2 h.disjoint
  f_eq_zero := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [SurfaceData.map] using h.f_eq_zero x hx
  smooth := by
    refine (eventually_nhdsSet_image_symm φ.toHomeomorph h.smooth).mono fun x' hx' => ?_
    exact ContMDiffAt.comp (g := S.f) (f := φ.symm) x' hx' φ.symm.contMDiff.contMDiffAt
  zeros := by
    refine (eventually_nhdsSet_image_symm φ.toHomeomorph h.zeros).mono fun x' hx' h0 => ?_
    refine (hx' h0).imp (fun hm => ⟨_, hm, ?_⟩) (fun hm => ⟨_, hm, ?_⟩) <;>
      exact φ.apply_symm_apply x'
  submersion := by
    rintro _ ⟨x, hx, rfl⟩
    have hS : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E2) S.f (φ.symm (φ x)) := by
      rw [φ.symm_apply_apply]
      exact (h.smooth.self_of_nhdsSet x hx).mdifferentiableAt (by simp)
    have hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ.symm (φ x) := φ.symm.mdifferentiable (by simp) _
    change Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E2) (S.f ∘ φ.symm) (φ x))
    rw [mfderiv_comp (φ x) hS hφ]
    obtain ⟨e, he⟩ := φ.symm.isInvertible_mfderiv (x := φ x) (by simp)
    have h1 := h.submersion x hx
    rw [← φ.symm_apply_apply x] at h1
    rw [← he]
    exact h1.comp e.surjective

namespace Filling

variable {c : SurfaceData W} {c' : SurfaceData W'}

/-- **Push a lasagna filling forward** along an orientation-preserving diffeomorphism. The
links and labels are unchanged. -/
def map (F : Filling H W o c) (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W')
    (hφ : ∀ x, IsOrientationPreservingAt o o' φ x) (hc : c'.IsMapOf φ.toEquiv c) :
    Filling H W' o' c' where
  n := F.n
  chart i := φ ∘ F.chart i
  link := F.link
  label := F.label
  surface := F.surface.map φ.toEquiv
  isBallChart i := (F.isBallChart i).comp_diffeomorph φ hφ
  disjoint i j hij := by
    simp only [Function.onFun, image_comp]
    exact (disjoint_image_iff φ.injective).2 (F.disjoint hij)
  isFramedSurface := by
    have := F.isFramedSurface.map φ
    simpa only [image_iUnion, image_comp] using this
  collar i := by
    refine (F.collar i).mono fun y hy => ?_
    simpa [SurfaceData.map, φ.injective.mem_set_image] using hy
  end_eq := by
    have : ∀ᶠ x' in cocompact W', F.surface.f (φ.symm x') = c.f (φ.symm x') ∧
        (φ.symm x' ∈ F.surface.carrier ↔ φ.symm x' ∈ c.carrier) :=
      eventually_cocompact_symm φ.toHomeomorph F.end_eq
    filter_upwards [this, hc] with x' hx' hc'
    exact ⟨hx'.1.trans hc'.1.symm, ((F.surface.mem_map_carrier _ x').trans hx'.2).trans hc'.2.symm⟩

variable (F : Filling H W o c) (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W')
  (hφ : ∀ x, IsOrientationPreservingAt o o' φ x) (hc : c'.IsMapOf φ.toEquiv c)

@[simp] theorem map_n : (F.map φ hφ hc).n = F.n := rfl
@[simp] theorem map_chart (i : Fin F.n) : (F.map φ hφ hc).chart i = φ ∘ F.chart i := rfl
@[simp] theorem map_link (i : Fin F.n) : (F.map φ hφ hc).link i = F.link i := rfl
@[simp] theorem map_label (i : Fin F.n) : (F.map φ hφ hc).label i = F.label i := rfl
@[simp] theorem map_surface : (F.map φ hφ hc).surface = F.surface.map φ.toEquiv := rfl
@[simp] theorem map_tag (i : Fin F.n) : (F.map φ hφ hc).tag i = F.tag i := rfl

theorem map_updateLabel (i : Fin F.n) (v : H (F.link i)) :
    (F.updateLabel i v).map φ hφ hc = (F.map φ hφ hc).updateLabel i v := rfl

variable {F φ}

/-- The push-forward respects isotopy: the diffeotopy is conjugated by `φ`. -/
theorem IsotopicAlong.map {F' : Filling H W o c} {Φ e} (h : F.IsotopicAlong F' Φ e) :
    (F.map φ hφ hc).IsotopicAlong (F'.map φ hφ hc) (Φ.transDiffeomorph φ) e := by
  obtain ⟨⟨K, hK, hΦK⟩, htag, hchart, hsurf, hf⟩ := h
  have hfin : ∀ x', (Φ.transDiffeomorph φ).final x' = φ (Φ.final (φ.symm x')) := fun x' => by
    rw [TauCeti.Diffeotopy.final_transDiffeomorph]
    rfl
  refine ⟨⟨φ '' K, hK.image φ.continuous, fun t x' hx' => ?_⟩, htag,
    fun i => (hchart i).mono fun y hy => ?_, ?_, ?_⟩
  · rw [TauCeti.Diffeotopy.transDiffeomorph_apply, hΦK t (φ.symm x') fun hmem =>
      hx' ⟨_, hmem, φ.apply_symm_apply x'⟩]
    exact φ.apply_symm_apply x'
  · change φ (F'.chart (e i) y) = (Φ.transDiffeomorph φ).final (φ (F.chart i y))
    rw [hfin, φ.symm_apply_apply, hy]
  · ext x'
    simp only [map_surface, SurfaceData.mem_map_carrier, hsurf, mem_image, hfin]
    constructor
    · rintro ⟨x, hx, hxx⟩
      refine ⟨φ x, by simpa using hx, ?_⟩
      have := congrArg φ hxx
      simpa using this
    · rintro ⟨y', hy', rfl⟩
      exact ⟨_, hy', by simp⟩
  · have := eventually_nhdsSet_image_symm φ.toHomeomorph hf
    refine this.mono fun x' hx' => ?_
    simp only [map_surface, SurfaceData.map_f, hfin]
    simpa using hx'

/-- A geometric isotopy pushes forward with the same index identification. -/
theorem Isotopic.map {F' : Filling H W o c} (h : F.Isotopic F') :
    (F.map φ hφ hc).Isotopic (F'.map φ hφ hc) :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, h.map hφ hc⟩

/-- The push-forward respects ball substitution, with the same filling of the ball. -/
theorem IsSubstAlong.map {i : Fin F.n} {G : BallFilling H (F.link i)} {F' : Filling H W o c}
    {e} (h : F.IsSubstAlong i G F' e) :
    (F.map φ hφ hc).IsSubstAlong i G (F'.map φ hφ hc) e := by
  obtain ⟨h₁, h₂, hsurf, hf₁, hf₂⟩ := h
  refine ⟨fun j => ⟨(h₁ j).1, (h₁ j).2.mono fun y hy => ?_⟩,
    fun j => ⟨(h₂ j).1, (h₂ j).2.mono fun y hy => ?_⟩, ?_, ?_, ?_⟩
  · exact congrArg φ hy
  · exact congrArg φ hy
  · ext x'
    simp only [map_surface, SurfaceData.mem_map_carrier, hsurf, mem_union, map_chart,
      mem_image, Function.comp_apply]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, by simpa using congrArg φ hyx⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp⟩
  · have := eventually_nhdsSet_image_symm φ.toHomeomorph hf₁
    exact this
  · refine hf₂.mono fun y hy => ?_
    simpa using hy

/-- A geometric substitution pushes forward with the same index identification. -/
theorem IsSubst.map {i : Fin F.n} {G : BallFilling H (F.link i)} {F' : Filling H W o c}
    (h : F.IsSubst i G F') :
    (F.map φ hφ hc).IsSubst i G (F'.map φ hφ hc) :=
  let ⟨e, h⟩ := h
  ⟨e, h.map hφ hc⟩

section Signed

variable {k : Type} [CommRing k] [∀ ℓ, AddCommGroup (H ℓ)] [∀ ℓ, Module k (H ℓ)]
  {grade : ∀ ℓ, ℤ → Submodule k (H ℓ)}

/-- A push-forward retains the signed input transport (F l.203–207). -/
theorem SignedIsotopy.map {F' : Filling H W o c} {ε : ℤˣ}
    (h : F.SignedIsotopy grade F' ε) :
    (F.map φ hφ hc).SignedIsotopy grade (F'.map φ hφ hc) ε :=
  match h with
  | .ordered h he => .ordered (h.map hφ hc) he
  | .homogeneous h degree hd => .homogeneous (h.map hφ hc) degree hd

/-- A push-forward retains the signed transport of the flat inputs (F l.207–210). -/
theorem SignedSubst.map {i : Fin F.n} {G : BallFilling H (F.link i)} {F' : Filling H W o c}
    {ε : ℤˣ} (h : F.SignedSubst grade i G F' ε) :
    (F.map φ hφ hc).SignedSubst grade i G (F'.map φ hφ hc) ε :=
  match h with
  | .ordered ⟨e, he, h⟩ => .ordered ⟨e, he, h.map hφ hc⟩
  | .homogeneous h outer inner ho hi => .homogeneous (h.map hφ hc) outer inner ho hi

end Signed

variable (F φ)

/-- Pushing forward and back gives the original filling. -/
theorem map_map_symm (hφ' : ∀ x', IsOrientationPreservingAt o' o φ.symm x')
    (hc' : c.IsMapOf φ.symm.toEquiv c') :
    (F.map φ hφ hc).map φ.symm hφ' hc' = F := by
  obtain ⟨n, chart, link, label, ⟨S, f⟩, _, _, _, _, _⟩ := F
  simp only [Filling.map, Filling.mk.injEq, heq_eq_eq, true_and, SurfaceData.map,
    SurfaceData.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext i y
    simp
  · ext x
    simp
  · funext x
    simp

/-- Pulling back and pushing forward gives the original filling. -/
theorem map_symm_map (F' : Filling H W' o' c')
    (hφ' : ∀ x', IsOrientationPreservingAt o' o φ.symm x')
    (hc' : c.IsMapOf φ.symm.toEquiv c') :
    (F'.map φ.symm hφ' hc').map φ hφ hc = F' := by
  obtain ⟨n, chart, link, label, ⟨S, f⟩, _, _, _, _, _⟩ := F'
  simp only [Filling.map, Filling.mk.injEq, heq_eq_eq, true_and, SurfaceData.map,
    SurfaceData.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext i y
    simp
  · ext x
    simp
  · funext x
    simp

end Filling

namespace Skein

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k} {c : SurfaceData W}
  {c' : SurfaceData W'}

/-- Linear maps out of the skein module are determined by their values on fillings. -/
theorem hom_ext {M : Type} [AddCommGroup M] [Module k M] {f g : Skein A W o c →ₗ[k] M}
    (h : ∀ F, f (mk F) = g (mk F)) : f = g :=
  LinearMap.ext_on_range span_range_mk h

/-- The map of skein lasagna modules induced by an orientation-preserving diffeomorphism. -/
noncomputable def map (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W') (hφ : ∀ x, IsOrientationPreservingAt o o' φ x)
    (hc : c'.IsMapOf φ.toEquiv c) : Skein A W o c →ₗ[k] Skein A W' o' c' :=
  lift (fun F => mk (F.map φ hφ hc))
    (fun _ _ _ h => mk_eq_of_signedIsotopy (h.map hφ hc))
    (fun _ _ _ _ _ hG h hv => mk_eq_of_signedSubst hG (h.map hφ hc) hv)
    (fun F i v w => mk_updateLabel_add (F.map φ hφ hc) i v w)
    (fun F i a v => mk_updateLabel_smul (F.map φ hφ hc) i a v)

@[simp] theorem map_mk (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W') (hφ : ∀ x, IsOrientationPreservingAt o o' φ x)
    (hc : c'.IsMapOf φ.toEquiv c) (F : Filling A.H W o c) :
    map φ hφ hc (mk F) = mk (F.map φ hφ hc) :=
  lift_mk _ _ _ _ _ F

/-- **Diffeomorphism invariance of the skein lasagna module.** An orientation-preserving
diffeomorphism `φ : W ≃ₘ W'` carrying the boundary condition `c` to `c'` (outside a compact
set) induces a linear equivalence `S₀(W; c) ≃ S₀(W'; c')`, sending the class of a filling to the
class of its image. -/
noncomputable def mapEquiv (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W')
    (hφ : ∀ x, IsOrientationPreservingAt o o' φ x) (hc : c'.IsMapOf φ.toEquiv c) :
    Skein A W o c ≃ₗ[k] Skein A W' o' c' :=
  have hφ' : ∀ x', IsOrientationPreservingAt o' o φ.symm x' := fun x' =>
    (hφ (φ.symm x')).diffeomorph_symm (by simp)
  have hc' : c.IsMapOf φ.symm.toEquiv c' := SurfaceData.IsMapOf.symm (φ := φ.toHomeomorph) hc
  LinearEquiv.ofLinearMap (map φ hφ hc) (map φ.symm hφ' hc')
    (hom_ext fun F' => by
      simp only [LinearMap.comp_apply, map_mk, LinearMap.id_apply]
      rw [Filling.map_symm_map])
    (hom_ext fun F => by
      simp only [LinearMap.comp_apply, map_mk, LinearMap.id_apply]
      rw [Filling.map_map_symm])

@[simp] theorem mapEquiv_mk (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W')
    (hφ : ∀ x, IsOrientationPreservingAt o o' φ x) (hc : c'.IsMapOf φ.toEquiv c)
    (F : Filling A.H W o c) : mapEquiv φ hφ hc (mk F) = mk (F.map φ hφ hc) :=
  map_mk φ hφ hc F

/-- **Diffeomorphism invariance for closed four-manifolds**: the skein lasagna modules of
closed oriented four-manifolds related by an orientation-preserving diffeomorphism are
isomorphic, whatever the (vacuous) boundary conditions. -/
noncomputable def mapEquivOfCompact [CompactSpace W'] (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W')
    (hφ : ∀ x, IsOrientationPreservingAt o o' φ x) (c : SurfaceData W) (c' : SurfaceData W') :
    Skein A W o c ≃ₗ[k] Skein A W' o' c' :=
  mapEquiv φ hφ (SurfaceData.isMapOf_of_compact c' φ.toEquiv c)

/-- **Diffeomorphism invariance, unoriented form**: a diffeomorphism of closed four-manifolds
carries any orientation `o` of the source to an orientation `o'` of the target for which the
skein lasagna modules are isomorphic. This is the form used for the headline (X l.62-64). -/
theorem exists_mapEquiv_of_diffeomorph [CompactSpace W] (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W')
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)
    (c' : SurfaceData W') :
    ∃ o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4),
      Nonempty (Skein A W o c ≃ₗ[k] Skein A W' o' c') := by
  have hf : ContMDiff (𝓡 4) (𝓡 4) 1 φ.symm := φ.symm.contMDiff.of_le (by simp)
  have hdf : ∀ x', (mfderiv (𝓡 4) (𝓡 4) φ.symm x').IsInvertible := fun x' =>
    φ.symm.isInvertible_mfderiv (by simp)
  refine ⟨o.pullback hf hdf (by simp), ⟨(mapEquivOfCompact φ.symm (fun x' => ?_) c' c).symm⟩⟩
  exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback o hf hdf _ x'

end Skein

end ExoticS4
