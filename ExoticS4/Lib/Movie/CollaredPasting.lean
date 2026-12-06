/-
Pasting actual framed germs in common ambient collar coordinates (F l.709-713).
-/
module

public import ExoticS4.Lib.Movie.Germs

/-!
# Framed surface pasting on open collar extensions

The domains overlap along open extensions of the cutting faces. The assembly
uses the entire framing function on each overlap, including at a three-way
intersection. Local framedness gives framedness of the paste.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]

/-- F l.709-713: the framed-surface conditions local at one point of a collar
extension, with the original open input-ball holes. -/
structure FramedAt (S : SurfaceData W) (hole : Set W) (x : W) : Prop where
  closed : x ∉ S.carrier → ∀ᶠ y in 𝓝 x, y ∉ S.carrier
  valid : x ∈ S.carrier → x ∉ hole ∧ S.f x = 0 ∧
    Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x) ∧
    ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f y ∧
      (S.f y = 0 → y ∈ S.carrier ∨ y ∈ hole)

variable {S T R : SurfaceData W} {hole U V A : Set W} {x : W}

/-- F l.709-713: a framed surface gives the local conditions on any collar
extension. -/
theorem FramedAt.of_isFramedSurface (h : IsFramedSurface S hole) (x : W) :
    FramedAt S hole x :=
  ⟨fun hx => h.isClosed.isOpen_compl.mem_nhds hx,
    fun hx => ⟨Set.disjoint_left.mp h.disjoint hx, h.f_eq_zero x hx, h.submersion x hx,
      (h.smooth.and h.zeros).filter_mono (nhds_le_nhdsSet hx)⟩⟩

/-- F l.709-713: open collar agreement transfers both the carrier conditions and
the full rank-two differential. -/
theorem FramedAt.congr (h : FramedAt S hole x)
    (he : ∀ᶠ y in 𝓝 x, (y ∈ S.carrier ↔ y ∈ T.carrier) ∧ S.f y = T.f y) :
    FramedAt T hole x where
  closed hnot := ((h.closed (fun hs => hnot (he.self_of_nhds.1.mp hs))).and he).mono
    fun _ hy ht => hy.1 (hy.2.1.mpr ht)
  valid ht :=
    let ⟨hhole, hzero, hrank, hnear⟩ := h.valid (he.self_of_nhds.1.mpr ht)
    let heq : S.f =ᶠ[𝓝 x] T.f := he.mono fun _ hy => hy.2
    let hderiv : mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x = mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f x :=
      heq.mfderiv_eq
    let heqNear : ∀ᶠ y in 𝓝 x, S.f =ᶠ[𝓝 y] T.f := heq.eventually_nhds
    ⟨hhole, heq.self_of_nhds.symm.trans hzero, hderiv ▸ hrank,
      (hnear.and (he.and heqNear)).mono fun y ⟨hy, hxy, hfy⟩ =>
        ⟨hy.1.congr_of_eventuallyEq (show S.f =ᶠ[𝓝 y] T.f from hfy).symm,
          fun hz => (hy.2 (hxy.2.trans hz)).imp hxy.1.mp id⟩⟩

/-- F l.709-713: the local collar checks suffice for the original global
framed-surface predicate. -/
theorem isFramedSurface_of_framedAt (h : ∀ x, FramedAt S hole x) :
    IsFramedSurface S hole where
  isClosed := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => (h x).closed hx)
  disjoint := Set.disjoint_left.mpr fun x hx => ((h x).valid hx).1
  f_eq_zero x hx := ((h x).valid hx).2.1
  smooth := eventually_nhdsSet_iff_forall.mpr fun x hx =>
    (((h x).valid hx).2.2.2).mono fun _ hy => hy.1
  zeros := eventually_nhdsSet_iff_forall.mpr fun x hx =>
    (((h x).valid hx).2.2.2).mono fun _ hy => hy.2
  submersion x hx := ((h x).valid hx).2.2.1

/-- F l.709-713: equality of carriers and exact framing functions on the actual
overlaps of the open collar extensions. -/
def AgreeOn (S T : SurfaceData W) (U : Set W) : Prop :=
  ∀ x ∈ U, (x ∈ S.carrier ↔ x ∈ T.carrier) ∧ S.f x = T.f x

/-- F l.709-713: paste the two framed surfaces on their open extensions. The
defining function outside both domains is immaterial to this paste. -/
def pasteSurface (S T : SurfaceData W) (U V : Set W) : SurfaceData W where
  carrier := (S.carrier ∩ U) ∪ (T.carrier ∩ V)
  f := (by classical exact U.piecewise S.f T.f)

omit [TopologicalSpace W] [ChartedSpace E4 W] in
/-- F l.709-713: reading the first extension after pasting recovers its carrier
and framing at every point of its domain. -/
theorem pasteSurface_agree_left (h : AgreeOn S T (U ∩ V)) :
    AgreeOn (pasteSurface S T U V) S U := by
  classical
  intro x hx
  exact ⟨⟨fun hy => hy.elim And.left (fun hy => (h x ⟨hx, hy.2⟩).1.mpr hy.1),
    fun hy => Or.inl ⟨hy, hx⟩⟩, Set.piecewise_eq_of_mem _ _ _ hx⟩

omit [TopologicalSpace W] [ChartedSpace E4 W] in
/-- F l.709-713: reading the second extension after pasting recovers its carrier
and framing throughout its domain as well. -/
theorem pasteSurface_agree_right (h : AgreeOn S T (U ∩ V)) :
    AgreeOn (pasteSurface S T U V) T V := by
  classical
  exact fun x hx => ⟨⟨fun hy => hy.elim (fun hy => (h x ⟨hy.2, hx⟩).1.mp hy.1)
    And.left, fun hy => Or.inr ⟨hy, hx⟩⟩,
    if hu : x ∈ U then (Set.piecewise_eq_of_mem U S.f T.f hu).trans (h x ⟨hu, hx⟩).2
    else Set.piecewise_eq_of_notMem U S.f T.f hu⟩

omit [TopologicalSpace W] [ChartedSpace E4 W] in
/-- F l.709-713: both orders of evaluation of the piecewise definition give the
same framed surface data in the common ambient coordinates. -/
theorem pasteSurface_assoc :
    pasteSurface (pasteSurface S T U V) R (U ∪ V) A =
      pasteSurface S (pasteSurface T R V A) U (V ∪ A) := by
  simp only [pasteSurface, SurfaceData.mk.injEq]
  exact ⟨Set.ext fun x => by
      simp only [mem_union, mem_inter_iff]
      tauto,
    funext fun x => by
      classical
      by_cases hu : x ∈ U <;> by_cases hv : x ∈ V <;> simp [piecewise, hu, hv]⟩

/-- F l.709-713: pasting two compatible local framed sheets constructs a framed
sheet throughout the union, including the overlap. -/
theorem framedAt_pasteSurface (h : AgreeOn S T (U ∩ V))
    (hU : IsOpen U) (hV : IsOpen V) (hS : ∀ x ∈ U, FramedAt S hole x)
    (hT : ∀ x ∈ V, FramedAt T hole x) (hx : x ∈ U ∪ V) :
    FramedAt (pasteSurface S T U V) hole x :=
  hx.elim
    (fun hu => (hS x hu).congr ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hu).mono fun y hy =>
      ⟨(pasteSurface_agree_left h y hy).1.symm, (pasteSurface_agree_left h y hy).2.symm⟩))
    (fun hv => (hT x hv).congr ((show ∀ᶠ y in 𝓝 x, y ∈ V from hV.mem_nhds hv).mono fun y hy =>
      ⟨(pasteSurface_agree_right h y hy).1.symm, (pasteSurface_agree_right h y hy).2.symm⟩))

/-- F l.709-713: a framed sheet on a cap continued to an open collar domain
in the common ambient manifold. -/
structure CollaredSheet (W : Type) [TopologicalSpace W] [ChartedSpace E4 W]
    (hole : Set W) where
  /-- The open ambient domain of the continued cap. -/
  domain : Set W
  open_domain : IsOpen domain
  /-- The carrier and defining function read on the extension domain. -/
  surface : SurfaceData W
  framed : ∀ x ∈ domain, FramedAt surface hole x

namespace CollaredSheet

variable (P Q B : CollaredSheet W hole)

/-- F l.709-713: two continued sheets agree through their common collar. -/
def Compatible : Prop :=
  AgreeOn P.surface Q.surface (P.domain ∩ Q.domain)

/-- F l.709-713: the pasted extension on the union of the two collar domains. -/
def paste (h : P.Compatible Q) : CollaredSheet W hole where
  domain := P.domain ∪ Q.domain
  open_domain := P.open_domain.union Q.open_domain
  surface := pasteSurface P.surface Q.surface P.domain Q.domain
  framed := fun _ => framedAt_pasteSurface h P.open_domain Q.open_domain P.framed Q.framed

/-- F l.711-713: the first pair's paste remains compatible with the third cap
on its entire overlap, including the common surface. -/
theorem paste_compatible (hPQ : P.Compatible Q) (hPB : P.Compatible B)
    (hQB : Q.Compatible B) : (P.paste Q hPQ).Compatible B :=
  fun x hx => hx.1.elim
    (fun hp => ⟨(pasteSurface_agree_left hPQ x hp).1.trans (hPB x ⟨hp, hx.2⟩).1,
      (pasteSurface_agree_left hPQ x hp).2.trans (hPB x ⟨hp, hx.2⟩).2⟩)
    (fun hq => ⟨(pasteSurface_agree_right hPQ x hq).1.trans (hQB x ⟨hq, hx.2⟩).1,
      (pasteSurface_agree_right hPQ x hq).2.trans (hQB x ⟨hq, hx.2⟩).2⟩)

/-- F l.711-713: the first cap remains compatible with the last pair's paste
on its entire overlap. -/
theorem compatible_paste (hPQ : P.Compatible Q) (hPB : P.Compatible B)
    (hQB : Q.Compatible B) : P.Compatible (Q.paste B hQB) :=
  fun x hx => hx.2.elim
    (fun hq => ⟨(hPQ x ⟨hx.1, hq⟩).1.trans (pasteSurface_agree_left hQB x hq).1.symm,
      (hPQ x ⟨hx.1, hq⟩).2.trans (pasteSurface_agree_left hQB x hq).2.symm⟩)
    (fun hb => ⟨(hPB x ⟨hx.1, hb⟩).1.trans (pasteSurface_agree_right hQB x hb).1.symm,
      (hPB x ⟨hx.1, hb⟩).2.trans (pasteSurface_agree_right hQB x hb).2.symm⟩)

/-- F l.709-713: a paste whose collar domains cover the ambient manifold is
globally framed. -/
theorem isFramedSurface (hcover : P.domain = univ) :
    IsFramedSurface P.surface hole :=
  isFramedSurface_of_framedAt fun x => P.framed x (hcover ▸ mem_univ x)

end CollaredSheet

section Filling

open Metric

variable [IsManifold (𝓡 4) ∞ W] {H : FramedLink → Type}
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- F l.700-713: one unchanged labeled ball in a cap's ambient coordinates. -/
structure PastingBall (H : FramedLink → Type)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) where
  /-- The original oriented ball chart in the common ambient manifold. -/
  chart : E4 → W
  /-- The framed link read in that chart. -/
  link : FramedLink
  /-- The original label in the space for that framed link. -/
  label : H link
  isBallChart : IsBallChart o chart

namespace PastingBall

variable (b : PastingBall H o)

/-- The open hole omitted from the sheet. -/
def openBall : Set W := b.chart '' ball 0 1

/-- The closed ball, which must fit inside its cap's extension domain. -/
def closedBall : Set W := b.chart '' Metric.closedBall 0 1

/-- F l.700-713: radial collar data with the complete original framing. -/
def CollaredBy (S : SurfaceData W) : Prop :=
  ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
    S.f (b.chart y) = b.link.f y ∧
      (1 ≤ ‖y‖ → (b.chart y ∈ S.carrier ↔ y ∈ b.link.cone))

/-- F l.700-713: ball clearance and open collar agreement preserve the radial
input collar with its original link and framing. -/
theorem collaredBy_of_agree (hdom : b.closedBall ⊆ U) (hU : IsOpen U)
    (hST : AgreeOn S T U) (h : b.CollaredBy S) : b.CollaredBy T := by
  obtain ⟨D, _, hD, _, hlocal⟩ := b.isBallChart
  have hnear : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), b.chart y ∈ U :=
    eventually_nhdsSet_iff_forall.mpr fun y hy =>
      let hy' := sphere_subset_closedBall hy
      (hlocal y (hD hy')).1.contMDiffAt.continuousAt
        (hU.mem_nhds (hdom (mem_image_of_mem b.chart hy')))
  exact (h.and hnear).mono fun y ⟨hy, hyU⟩ =>
    let ha := hST (b.chart y) hyU
    ⟨ha.2.symm.trans hy.1, fun hn => ha.1.symm.trans (hy.2 hn)⟩

end PastingBall

namespace CollaredSheet

variable {ι : Type} {n : ℕ} (balls : ι → PastingBall H o)
  (P : CollaredSheet W (⋃ i, (balls i).openBall))

/-- F l.709-713: make a genuine filling from the globally assembled sheet and
its original ball charts, links and labels. The enumeration only chooses indices. -/
def toFilling (e : Fin n ≃ ι) (hc : P.domain = univ)
    (hd : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    (hb : ∀ i, (balls i).CollaredBy P.surface)
    (he : ∀ᶠ x in cocompact W,
      P.surface.f x = c.f x ∧ (x ∈ P.surface.carrier ↔ x ∈ c.carrier)) :
    Filling H W o c where
  n := n
  chart i := (balls (e i)).chart
  link i := (balls (e i)).link
  label i := (balls (e i)).label
  surface := P.surface
  isBallChart i := (balls (e i)).isBallChart
  disjoint := fun _ _ hij => hd (e.injective.ne hij)
  isFramedSurface := by
    exact (e.surjective.iUnion_comp (fun i => (balls i).openBall)).symm ▸ P.isFramedSurface hc
  collar i := hb (e i)
  end_eq := he

/-- F l.709-713: comparison of two assemblies on the common ambient manifold
with identical surface data. The equivalence matches each ball by its source
index, including its dependent label. -/
theorem toFilling_isotopic {m : ℕ}
    (Q : CollaredSheet W (⋃ i, (balls i).openBall))
    (e : Fin n ≃ ι) (e' : Fin m ≃ ι) (hc : P.domain = univ) (hc' : Q.domain = univ)
    (hd : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    (hb : ∀ i, (balls i).CollaredBy P.surface) (hb' : ∀ i, (balls i).CollaredBy Q.surface)
    (he : ∀ᶠ x in cocompact W,
      P.surface.f x = c.f x ∧ (x ∈ P.surface.carrier ↔ x ∈ c.carrier))
    (he' : ∀ᶠ x in cocompact W,
      Q.surface.f x = c.f x ∧ (x ∈ Q.surface.carrier ↔ x ∈ c.carrier))
    (hs : P.surface = Q.surface) :
    (P.toFilling balls e hc hd hb he).Isotopic (Q.toFilling balls e' hc' hd hb' he') :=
  Filling.isotopic_of_sameGerm _ _ (e.trans e'.symm)
    (fun i => congrArg (fun j => Sigma.mk (balls j).link (balls j).label)
      (e'.apply_symm_apply (e i)))
    (fun i => Filter.Eventually.of_forall fun y => congrArg (fun j => (balls j).chart y)
      (e'.apply_symm_apply (e i)))
    (Eq.subst (motive := fun surf => P.surface.SameGerm surf) hs
      (SurfaceData.SameGerm.refl P.surface))

variable (Q R : CollaredSheet W (⋃ i, (balls i).openBall))

/-- F l.709-713: the genuine pasted fillings exist in both bracketings of
three compatible cap extensions. Each input ball has a designated owner, lies
inside that cap's open domain and carries its original radial collar. The
stationary comparison includes the common surface and allows each bracketing
to enumerate the balls independently. -/
theorem exists_threeCap_reassociation {m : ℕ} (e : Fin n ≃ ι) (e' : Fin m ≃ ι)
    (hPQ : P.Compatible Q) (hPR : P.Compatible R) (hQR : Q.Compatible R)
    (hcover : (P.domain ∪ Q.domain) ∪ R.domain = univ)
    (hd : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    (hb : ∀ i,
      ((balls i).closedBall ⊆ P.domain ∧ (balls i).CollaredBy P.surface) ∨
      ((balls i).closedBall ⊆ Q.domain ∧ (balls i).CollaredBy Q.surface) ∨
      ((balls i).closedBall ⊆ R.domain ∧ (balls i).CollaredBy R.surface))
    (he : ∀ᶠ x in cocompact W, ∀ D ∈ ({P, Q, R} : Set (CollaredSheet W _)),
      x ∈ D.domain → D.surface.f x = c.f x ∧ (x ∈ D.surface.carrier ↔ x ∈ c.carrier)) :
    ∃ F G : Filling H W o c,
      F.surface = ((P.paste Q hPQ).paste R (P.paste_compatible Q R hPQ hPR hQR)).surface ∧
      G.surface = (P.paste (Q.paste R hQR) (P.compatible_paste Q R hPQ hPR hQR)).surface ∧
      (∃ hn : F.n = n, ∀ i, F.tag (Fin.cast hn.symm i) = ⟨(balls (e i)).link, (balls (e i)).label⟩ ∧
        F.chart (Fin.cast hn.symm i) = (balls (e i)).chart) ∧
      (∃ hm : G.n = m, ∀ i,
        G.tag (Fin.cast hm.symm i) = ⟨(balls (e' i)).link, (balls (e' i)).label⟩ ∧
        G.chart (Fin.cast hm.symm i) = (balls (e' i)).chart) ∧ F.Isotopic G := by
  let PQ := P.paste Q hPQ
  let L := PQ.paste R (P.paste_compatible Q R hPQ hPR hQR)
  let J := P.paste (Q.paste R hQR) (P.compatible_paste Q R hPQ hPR hQR)
  have hL : ∀ D ∈ ({P, Q, R} : Set (CollaredSheet W _)), AgreeOn D.surface L.surface D.domain := by
    rintro D (hD | hD | hD) x hx
    · subst D
      exact let h₁ := pasteSurface_agree_left hPQ x hx
        let h₂ := pasteSurface_agree_left (P.paste_compatible Q R hPQ hPR hQR) x (Or.inl hx)
        ⟨h₁.1.symm.trans h₂.1.symm, h₁.2.symm.trans h₂.2.symm⟩
    · subst D
      exact let h₁ := pasteSurface_agree_right hPQ x hx
        let h₂ := pasteSurface_agree_left (P.paste_compatible Q R hPQ hPR hQR) x (Or.inr hx)
        ⟨h₁.1.symm.trans h₂.1.symm, h₁.2.symm.trans h₂.2.symm⟩
    · subst D
      exact let h := pasteSurface_agree_right (P.paste_compatible Q R hPQ hPR hQR) x hx
        ⟨h.1.symm, h.2.symm⟩
  have hballs : ∀ i, (balls i).CollaredBy L.surface := fun i =>
    let transfer := fun D hD
        (h : (balls i).closedBall ⊆ D.domain ∧ (balls i).CollaredBy D.surface) =>
      (balls i).collaredBy_of_agree h.1 D.open_domain (hL D hD) h.2
    (hb i).elim (transfer P (Or.inl rfl)) fun h => h.elim
      (transfer Q (Or.inr (Or.inl rfl))) (transfer R (Or.inr (Or.inr rfl)))
  have hEnd : ∀ᶠ x in cocompact W,
      L.surface.f x = c.f x ∧ (x ∈ L.surface.carrier ↔ x ∈ c.carrier) :=
    he.mono fun x hx =>
      let transfer := fun D hD hmem =>
        let ha := hL D hD x hmem
        let hc := hx D hD hmem
        ⟨ha.2.symm.trans hc.1, ha.1.symm.trans hc.2⟩
      (show x ∈ (P.domain ∪ Q.domain) ∪ R.domain from hcover ▸ mem_univ x).elim
        (fun h => h.elim (transfer P (Or.inl rfl)) (transfer Q (Or.inr (Or.inl rfl))))
        (transfer R (Or.inr (Or.inr rfl)))
  exact let hs : L.surface = J.surface := pasteSurface_assoc
    let hcJ : J.domain = univ := (union_assoc P.domain Q.domain R.domain).symm.trans hcover
    let hballsJ : ∀ i, (balls i).CollaredBy J.surface := hs ▸ hballs
    let hendJ : ∀ᶠ x in cocompact W,
        J.surface.f x = c.f x ∧ (x ∈ J.surface.carrier ↔ x ∈ c.carrier) := hs ▸ hEnd
    ⟨L.toFilling balls e hcover hd hballs hEnd,
      J.toFilling balls e' hcJ hd hballsJ hendJ, rfl, rfl,
      ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩,
      L.toFilling_isotopic balls J e e' hcover hcJ hd hballs hballsJ hEnd hendJ hs⟩

end CollaredSheet

end Filling

end ExoticS4.Movie
