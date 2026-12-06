/-
Construct protected product patches in a chosen reading chart (F l.587–601, 692–700).
-/
module

public import ExoticS4.Lib.Movie.BallProductRecut
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Protected framing in the reading height direction

A choice of reading coordinates must take the collar direction to the
actual vertical direction of the flag. Constancy of the framing along
that direction yields a rectangular patch with the full ordered equation.
The patch construction works at off-sheet offsets as well as on the sheet.
Compactness gives finitely many such patches on the closed protected locus.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric
open scoped Topology

variable {X : ClosedSmooth4}

namespace BallProductPatch

/-- Read the actual spatial carrier and full defining map at a chosen
height in the flag (F l.589–598). -/
def stillProfile (β : E4 → X) (S : SurfaceData X) (height : ℝ) :
    SurfaceData FlagProjectionSpace :=
  let place : FlagProjectionSpace → X := fun y => β (slabPoint (height, y))
  ⟨place ⁻¹' S.carrier, S.f ∘ place⟩

/-- A product patch uses the same ordered spatial germ as the physical
still at any of its heights, including at offsets outside the sheet
(F l.589–598). -/
theorem eventuallyEq_stillProfile {P : BallProductPatch} {β : E4 → X}
    {S : SurfaceData X} (h : P.Agrees β S) {z : E4} (hz : z ∈ P.tube) :
    P.profile.f =ᶠ[𝓝 (ballSpatialCoordinates z)] (stillProfile β S (z 2)).f :=
  have hnear : ∀ᶠ y in 𝓝 (ballSpatialCoordinates z), y ∈ P.spatial :=
    P.spatial.isOpen.mem_nhds hz.2
  hnear.mono fun y hy =>
    (h (slabPoint (z 2, y)) ((P.slabPoint_mem_tube _).mpr ⟨hz.1, hy⟩)).2.symm

/-- Construct a product tube in the actual reading coordinates. On an open
germ where the normal derivative in the reading height vanishes, the full
defining map and its zero set are the pullbacks of the actual spatial slice
(F l.589–598 and 698–700). -/
theorem exists_agrees_of_vertical_deriv {β : E4 → X} {S : SurfaceData X} {z : E4}
    (hzero : ∀ᶠ w in 𝓝 z, β w ∈ S.carrier ↔ S.f (β w) = 0)
    (hvert : ∀ᶠ w in 𝓝 z,
      HasDerivAt (fun t => S.f (β (slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2)) :
    ∃ P : BallProductPatch, z ∈ P.tube ∧ P.Agrees β S := by
  let slice : FlagProjectionSpace → X := fun y => β (slabPoint (z 2, y))
  let init : BallProductPatch := ⟨z 2 - 1, z 2 + 1, ⊤, stillProfile β S (z 2)⟩
  have hz : z ∈ init.tube :=
    ⟨⟨sub_lt_self _ zero_lt_one, lt_add_of_pos_right _ zero_lt_one⟩, mem_univ _⟩
  obtain ⟨P, hprof, hzP, hsub⟩ := init.exists_subpatch hz (hzero.and hvert)
  have hprop {w : E4} (hw : w ∈ P.tube) :
      (β w ∈ S.carrier ↔ S.f (β w) = 0) ∧
        HasDerivAt (fun t => S.f (β (slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2) :=
    (hsub hw).1
  refine ⟨P, hzP, fun w hw => ?_⟩
  let y := ballSpatialCoordinates w
  let normal : ℝ → E2 := fun t => S.f (β (slabPoint (t, y)))
  have hband {t : ℝ} (ht : t ∈ Ioo P.lower P.upper) : slabPoint (t, y) ∈ P.tube :=
    (P.slabPoint_mem_tube (t, y)).mpr ⟨ht, hw.2⟩
  have hd {t : ℝ} (ht : t ∈ Ioo P.lower P.upper) : HasDerivAt normal 0 t := by
    simpa only [slabPoint_height, slabPoint_spatial, normal] using (hprop (hband ht)).2
  have hconst : normal (w 2) = normal (z 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ ht => (hd ht).differentiableAt.differentiableWithinAt)
      (fun _ ht => (hd ht).deriv) hw.1 hzP.1
  have hw' : slabPoint (w 2, y) = w := by
    ext i
    fin_cases i <;> rfl
  have hn : S.f (β w) = S.f (slice y) := by
    simpa only [normal, slice, hw'] using hconst
  have hs : slice y ∈ S.carrier ↔ S.f (slice y) = 0 :=
    (hprop (hband hzP.1)).1
  rw [hprof]
  exact ⟨(hprop hw).1.trans ((congrArg (· = 0) hn).to_iff.trans hs.symm), hn⟩

/-- For a framed filling, the required zero-set equation holds on a ball-free
germ of an actual sheet contact (F l.589–598, 692–701). -/
theorem exists_agrees_on_filling {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : Filling H X o c) {β : E4 → X} {z : E4}
    (hβ : ContinuousAt β z) (hF : β z ∈ F.surface.carrier)
    (hclear : ∀ᶠ w in 𝓝 z, β w ∉ ⋃ i, F.chart i '' ball (0 : E4) 1)
    (hvert : ∀ᶠ w in 𝓝 z,
      HasDerivAt (fun t => F.surface.f (β (slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2)) :
    ∃ P : BallProductPatch, z ∈ P.tube ∧ P.Agrees β F.surface := by
  refine exists_agrees_of_vertical_deriv ?_ hvert
  have hzero := hβ.eventually (F.isFramedSurface.zeros.filter_mono (nhds_le_nhdsSet hF))
  exact (hzero.and hclear).mono fun w hw =>
    ⟨F.isFramedSurface.f_eq_zero _, fun he => (hw.1 he).resolve_right hw.2⟩

/-- A reading chart aligned with a framed collar retraction has zero
vertical derivative. The formula requires agreement of the retraction
along each whole vertical germ, including off-sheet paths
(F l.589–598, 692–700). -/
theorem vertical_deriv_of_retraction {β : E4 → X} {S : SurfaceData X}
    {W : Set X} {ρ : X → X} (hframe : EqOn (S.f ∘ ρ) S.f W) {w : E4}
    (halign : ∀ᶠ t in 𝓝 (w 2),
      let path := β (slabPoint (t, ballSpatialCoordinates w))
      path ∈ W ∧ ρ path = ρ (β w)) :
    HasDerivAt (fun t => S.f (β (slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2) :=
  (hasDerivAt_const (w 2) (S.f (ρ (β w)))).congr_of_eventuallyEq
    (halign.mono fun _ hp => (hframe hp.1).symm.trans (congrArg S.f hp.2))

end BallProductPatch

namespace BallReadingContext

variable {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
  {S : Syntax (Filling H X o c)}

/-- The protected contacts are compact even though the reading chart is
only assumed continuous near the closed reading ball (F l.589–598). -/
theorem isCompact_protectedContacts (b : BallReadingContext S) (F : Filling H X o c) :
    IsCompact {z | z ∈ closedBall (0 : E4) 1 ∧
      b.chart.val z ∈ closure (b.collars : Set X) ∧ b.chart.val z ∈ F.surface.carrier} :=
  let ⟨_, _, hBall, _, hloc⟩ := b.chart.property
  have hβ : ContinuousOn b.chart.val (closedBall 0 1) :=
    fun z hz => (hloc z (hBall hz)).1.contMDiffAt.continuousAt.continuousWithinAt
  (isCompact_closedBall _ _).of_isClosed_subset
    (hβ.preimage_isClosed_of_isClosed isClosed_closedBall
      (isClosed_closure.inter F.isFramedSurface.isClosed)) fun _ hz => hz.1

/-- Turn local actual collars into a finite set of shared admissible patches
on the closed protected locus. A patch predicate can require agreement for
several fillings or insist that all tubes lie in a prescribed fixed open
region (F l.589–598, 692–700). -/
theorem exists_finite_protectedPatches (b : BallReadingContext S) (F : Filling H X o c)
    (usable : BallProductPatch → Prop)
    (hlocal : ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
      b.chart.val z ∈ F.surface.carrier →
      ∃ P : BallProductPatch, z ∈ P.tube ∧ P.Agrees b.chart.val F.surface ∧ usable P) :
    ∃ patches : Finset BallProductPatch,
      (∀ P ∈ patches, P.Agrees b.chart.val F.surface ∧ usable P) ∧
      ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
        b.chart.val z ∈ F.surface.carrier → ∃ P ∈ patches, z ∈ P.tube := by
  classical
  let good := {P : BallProductPatch // P.Agrees b.chart.val F.surface ∧ usable P}
  obtain ⟨s, hcover⟩ := (b.isCompact_protectedContacts F).elim_finite_subcover
    (fun P : good => (P.val.tube : Set E4)) (fun P => P.val.tube.isOpen) (fun z hz => by
      obtain ⟨P, hzP, hP⟩ := hlocal z hz.1 hz.2.1 hz.2.2
      exact mem_iUnion.mpr ⟨⟨P, hP⟩, hzP⟩)
  refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · exact fun _ hP => let ⟨Q, _, he⟩ := Finset.mem_map.mp hP; he ▸ Q.property
  · intro z hz hcz hFz
    obtain ⟨P, hP, hzP⟩ := mem_iUnion₂.mp (hcover ⟨hz, hcz, hFz⟩)
    exact ⟨P.val, Finset.mem_map.mpr ⟨P, hP, rfl⟩, hzP⟩

/-- At the protected contacts of an actual filling, the vertical framing
equation and local ball clearance suffice to construct all the finite
product patches. This uses the chart's existing oriented ball parametrization
(F l.589–598 and 692–701). -/
theorem exists_finite_protectedPatches_of_vertical_deriv (b : BallReadingContext S)
    (F : Filling H X o c)
    (hlocal : ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
      b.chart.val z ∈ F.surface.carrier →
      (∀ᶠ w in 𝓝 z, b.chart.val w ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) ∧
        (∀ᶠ w in 𝓝 z, HasDerivAt (fun t => F.surface.f
          (b.chart.val (BallProductPatch.slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2))) :
    ∃ patches : Finset BallProductPatch,
      (∀ P ∈ patches, P.Agrees b.chart.val F.surface) ∧
      ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
        b.chart.val z ∈ F.surface.carrier → ∃ P ∈ patches, z ∈ P.tube := by
  obtain ⟨patches, hall, hcover⟩ := b.exists_finite_protectedPatches F (fun _ => True)
    (fun z hz hc hF => by
      obtain ⟨_, _, hBall, _, hloc⟩ := b.chart.property
      have hβ := (hloc z (hBall hz)).1.contMDiffAt.continuousAt
      obtain ⟨P, hzP, hP⟩ := BallProductPatch.exists_agrees_on_filling F hβ hF
        (hlocal z hz hc hF).1 (hlocal z hz hc hF).2
      exact ⟨P, hzP, hP, trivial⟩)
  exact ⟨patches, fun P hP => (hall P hP).1, hcover⟩

/-- The protected contacts with profiles from the actual stills. The
ordinary projection conditions can be checked directly in these profiles
before choosing the finite patch cover (F l.589–598). -/
def actualProtectedProfiles (b : BallReadingContext S) (F : Filling H X o c) :
    Set ProtectedProfilePoint :=
  {u | u.point ∈ closedBall (0 : E4) 1 ∧ b.chart.val u.point ∈ closure (b.collars : Set X) ∧
    b.chart.val u.point ∈ F.surface.carrier ∧
    u.profile = BallProductPatch.stillProfile b.chart.val F.surface (u.point 2)}

/-- Transfer the joint geometric ordinary-projection conditions to any
system of exact product patches. Crossings or triples may involve points
in different patches (F l.589–598 and the protected-profile condition). -/
theorem ordinaryProfiles_of_actual_stills (b : BallReadingContext S) (F : Filling H X o c)
    {patches : Set BallProductPatch}
    (hpatch : ∀ P ∈ patches, P.Agrees b.chart.val F.surface)
    (h : OrdinaryProtectedProfiles (b.actualProtectedProfiles F)) :
    OrdinaryProtectedProfiles (protectedProfilePoints
      (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches) := by
  let still (u : ProtectedProfilePoint) : ProtectedProfilePoint :=
    ⟨u.point, BallProductPatch.stillProfile b.chart.val F.surface (u.point 2)⟩
  have read {u : ProtectedProfilePoint} (hu : u ∈ protectedProfilePoints
      (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches) :
      still u ∈ b.actualProtectedProfiles F ∧
        u.profile.f =ᶠ[𝓝 (ballSpatialCoordinates u.point)] (still u).profile.f := by
    obtain ⟨hK, hcarrier, P, hP, htube, he⟩ := hu
    exact ⟨⟨hK.1, hK.2, ((hpatch P hP _ htube).1).mpr (he.symm ▸ hcarrier), rfl⟩,
      he ▸ BallProductPatch.eventuallyEq_stillProfile (hpatch P hP) htube⟩
  have normal {u : ProtectedProfilePoint} (hu : u ∈ protectedProfilePoints
      (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches) :
      u.normal = (still u).normal := (read hu).2.fderiv_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hs, hn⟩ := h.regular (still u) (read hu).1
    exact ⟨hs.congr_of_eventuallyEq (read hu).2, (normal hu).symm ▸ hn⟩
  · intro u hu v hv
    exact h.immersed (still u) (read hu).1 v (normal hu ▸ hv)
  · intro u hu w hw hpoint hproj v t hv ht
    exact h.crossing (still u) (read hu).1 (still w) (read hw).1 hpoint hproj v t
      (normal hu ▸ hv) (normal hw ▸ ht)
  · intro u hu w hw t ht
    exact h.noTriple (still u) (read hu).1 (still w) (read hw).1 (still t) (read ht).1

/-- Install a finite system of actual product patches in the reading
context. The ordinary projection is checked once on the physical stills,
so the result retains the joint certificate across all installed patches
(F l.589–598). -/
theorem exists_context_of_actual_stills (b : BallReadingContext S) (F : Filling H X o c)
    (h : OrdinaryProtectedProfiles (b.actualProtectedProfiles F))
    (hlocal : ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
      b.chart.val z ∈ F.surface.carrier →
      ∃ P : BallProductPatch, z ∈ P.tube ∧ P.Agrees b.chart.val F.surface) :
    ∃ (patches : Finset BallProductPatch)
      (hOrd : OrdinaryProtectedProfiles (protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches)),
      let B := { b with productPatches := patches, ordinaryProfiles := hOrd }
      B.HasProductCollars F := by
  obtain ⟨patches, hP, hCover⟩ := b.exists_finite_protectedPatches F (fun _ => True)
    (fun z hz hc hf =>
      let ⟨P, hzP, hP⟩ := hlocal z hz hc hf
      ⟨P, hzP, hP, trivial⟩)
  have hAgree : ∀ P ∈ (patches : Set BallProductPatch), P.Agrees b.chart.val F.surface :=
    fun P hp => (hP P hp).1
  exact ⟨patches, b.ordinaryProfiles_of_actual_stills F hAgree h, hCover, hAgree⟩

end BallReadingContext
end ExoticS4.Movie
