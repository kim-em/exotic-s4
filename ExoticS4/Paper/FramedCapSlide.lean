module

public import ExoticS4.Paper.Construction
public import ExoticS4.Paper.Manifold.PolygonCap
public import ExoticS4.Paper.Manifold.ExchangedAEndSlot

/-!
# Moving the framed cap tube to the mouth of slot 0|3

X 486–490, 665–671, 692–712, 8162–8173. Use the start of the circuit
on polygon zero as the origin of the angular coordinate. Carry the whole
compressed product chart, including the normal germs and the arcs between
opposite points. The continuation from the attaching annulus to the pushed-in
slot uses the product coordinates of its collar.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SeamVolume.CapSlide

open scoped Manifold ContDiff Topology unitInterval
open KnotBar.PolygonCap

/-- Parametrized torus and its two signed normal coordinates. -/
abbrev Tube := (Circle × Circle) × E2

/-- The scale decreases from one to one eighth, through strictly positive
values (X 692–712, 8164–8171). -/
def scale (s : ℝ) := 1 - 7 * s / 8

theorem scale_pos (s : I) : 0 < scale s := by
  unfold scale
  linarith [s.property.2]

/-- Positive dilation followed by translation in the normal plane. The torus
coordinates are stationary (X 701–712, 8164–8171). -/
def affine (b : E2) (s : ℝ) (z : E2) : E2 := s • b + scale s • z

/-- The two-sided smooth normal reparametrization at slide time s. -/
def normalDiffeo (b : E2) (s : I) : E2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ E2 where
  toFun := affine b s
  invFun w := (scale s)⁻¹ • (w - (s : ℝ) • b)
  left_inv z := by simp [affine, smul_smul, (scale_pos s).ne']
  right_inv w := by simp [affine, smul_smul, (scale_pos s).ne']
  contMDiff_toFun := (contDiff_const.add (contDiff_id.const_smul _)).contMDiff
  contMDiff_invFun := show ContMDiff (𝓡 2) (𝓡 2) ∞ (fun w : E2 =>
    (scale s)⁻¹ • (w - (s : ℝ) • b)) from
    (show ContDiff ℝ ∞ (fun w : E2 => (scale s)⁻¹ • (w - (s : ℝ) • b)) by fun_prop).contMDiff

/-- Use a fixed affine change of the original cap before applying the usual
compression defining the marked parallel pairs (X 8164–8169). -/
def movingCap {X : ClosedSmooth4} (c : TorusCap X) (b : E2) (s : I) : TorusCap X :=
  let d := (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).prodCongr (normalDiffeo b s)
  { ι := c.ι ∘ d
    injective := c.injective.comp d.injective
    isLocalDiffeomorph := fun p => (d.isLocalDiffeomorph p).comp (hg := c.isLocalDiffeomorph _) }

/-- Compact-open space of parametrized, nonsingular product tubes.
The complete chart transports the framing and any marked subspace in the
source, in particular the arc used for the bounding chain (X 8164–8169). -/
abbrev Tubes (X : ClosedSmooth4) := {f : C(Tube, X) //
  Function.Injective f ∧ IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ f}

/-- The tube of the actual compressed filling (X 8164–8169). -/
def tube {X : ClosedSmooth4} (c : TorusCap X) : Tubes X :=
  ⟨⟨c.pairsChart.ι, c.pairsChart.smooth.continuous⟩, c.pairsChart.injective,
    c.pairsChart.isLocalDiffeomorph⟩

theorem tube_apply {X : ClosedSmooth4} (c : TorusCap X) (b : E2) (s : I) (p : Tube) :
    (tube (movingCap c b s)).val p = c.ι (p.1, affine b s (torusPairsDisk p.2)) := rfl

/-- A framed isotopy of the compressed tube of the actual cap. The parameter
moves the entire signed sheet germ, not just its zero set (X 701–712, 8169–8171). -/
def radial {X : ClosedSmooth4} (c : TorusCap X) (b : E2) :
    Path (tube c) (tube (movingCap c b 1)) where
  toFun s := tube (movingCap c b s)
  continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry
    (fun s : I => (tube (movingCap c b s)).val) (c.smooth.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (((continuous_subtypeVal.comp continuous_fst).smul (continuous_const (y := b))).add
        ((by fun_prop : Continuous (fun q : I × Tube => 1 - 7 * (q.1 : ℝ) / 8)).smul
          ((torusPairsDisk.continuousOn.comp_continuous (continuous_snd.comp continuous_snd))
            (fun _ => by simp [torusPairsDisk]))))))).subtype_mk _
  source' := Subtype.ext (ContinuousMap.ext fun p => by simp [tube_apply, affine, scale]; rfl)
  target' := rfl

/-- The signed normal function of the moved filling, pulled back along the
moving tube, stays equal to the original function at every point. This
retains the opposite orientations and the framing magnitudes (X 8164–8171). -/
theorem transported_germ {X : ClosedSmooth4} (c : TorusCap X) (b : E2) (s : I) (p : Tube) :
    (torusSurface (tube (movingCap c b s)).val 1).f ((tube (movingCap c b s)).val p) =
      (torusSurface (tube c).val 1).f ((tube c).val p) :=
  (torusSurface_f_apply (tube (movingCap c b s)).property.1 1 p).trans
    (torusSurface_f_apply (tube c).property.1 1 p).symm

private theorem compressed_norm (z : E2) : ‖torusPairsDisk z‖ < 1 / 2 :=
  (OpenPartialHomeomorph.univBall_target (0 : E2) (by norm_num : (0 : ℝ) < 1 / 2) ▸
    torusPairsDisk.map_source (show z ∈ torusPairsDisk.source by simp [torusPairsDisk]) :
    torusPairsDisk z ∈ Metric.ball 0 (1 / 2)) |> mem_ball_zero_iff.mp

/-- The entire terminal normal disk fits in the physical attaching annulus.
The angular origin can be set at the first interface in the circuit of
polygon zero, independently of the scale of the two torus coordinates
(X 665–666, 692–712). -/
theorem at_mouth (b z : E2) (hb : ‖b‖ = 3 / 2) :
    1 < ‖affine b 1 (torusPairsDisk z)‖ ∧ ‖affine b 1 (torusPairsDisk z)‖ < 2 :=
  have small : ‖scale 1 • torusPairsDisk z‖ < 1 / 8 := by
    rw [norm_smul, Real.norm_eq_abs, show scale 1 = 1 / 8 by norm_num [scale],
      abs_of_pos (by norm_num)]
    linarith [compressed_norm z]
  by
    simp only [affine, one_smul]
    constructor <;> linarith [norm_add_le b (scale 1 • torusPairsDisk z),
      norm_le_add_norm_add b (scale 1 • torusPairsDisk z)]

/-- In the sphere's product coordinates the closed disk has radius one.
The full mouth misses all four deleted caps (X 429–434, 701–712). -/
theorem mouth_off_disks {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂) (b : E2)
    (hb : ‖b‖ = 3 / 2) (p : Tube) :
    (K.cap 0).ι (p.1, affine b 1 (torusPairsDisk p.2)) ∉ ⋃ j, (K.cap j).closedDisk := by
  intro h
  obtain ⟨j, q, hq, eq⟩ := Set.mem_iUnion.mp h
  by_cases hj : j = 0
  · subst j
    exact (at_mouth b p.2 hb).1.not_ge ((congrArg (fun x : Tube => ‖x.2‖) ((K.cap 0).injective eq)) ▸ hq)
  · exact Set.disjoint_left.mp (K.cap_disjoint j 0 hj) ⟨q, eq⟩ ⟨_, rfl⟩

/-- The attached four-cap atlas has cutoff radius one half. Scaling both
normal coordinates carries the sphere's radius-one cutoff to this cutoff
and preserves their signs (X 429–434, 701–712). -/
def capCoordinate (p : Tube) (hp : ‖p.2‖ < 2) : Cap :=
  (p.1, ⟨Complex.orthonormalBasisOneI.repr.symm ((1 / 2 : ℝ) • p.2), mem_ball_zero_iff.mpr
    (by rw [LinearIsometryEquiv.norm_map, norm_smul]; norm_num; linarith)⟩)

/-- The terminal tube point in the actual cap of the four-cap attachment
(X 692–712, 8164–8171). -/
def mouthPoint (b : E2) (hb : ‖b‖ = 3 / 2) (p : Tube) : Cap :=
  capCoordinate (p.1, affine b 1 (torusPairsDisk p.2)) (at_mouth b p.2 hb).2

/-- At the endpoint both readings of the tube are the same physical points
in the four-cap gluing (X 486–490, 705–712). -/
theorem mouth_in_exterior {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → Collar W) (b : E2) (hb : ‖b‖ = 3 / 2) (p : Tube) :
    includeCap C 0 (mouthPoint b hb p) =
      includeExterior C ((C 0).chart.symm (mouthPoint b hb p)) :=
  includeCap_eq_exterior C 0 (by
    change 1 / 2 < ‖Complex.orthonormalBasisOneI.repr.symm ((1 / 2 : ℝ) • _)‖
    rw [LinearIsometryEquiv.norm_map, norm_smul]
    norm_num
    linarith [(at_mouth b p.2 hb).1])

/-- In the exchanged A-end chart the two angles are the phases of d and v.
Choose radii strictly inside its open annuli, using the two real coordinates
of the compressed normal disk as radial variations (X 500–504, 535–536,
665–666). -/
def slotPolar (s : I) (p : Tube) : ℂ × ℂ :=
  let z := torusPairsDisk p.2
  (((4 + (2 / 5 - z 0) / 2 : ℝ) : ℂ) * (p.1.1 : ℂ),
    ((7 / 16 - 3 * s / 16 - z 1 / 16 : ℝ) : ℂ) * (p.1.2 : ℂ))

private theorem coord_bound (z : E2) (i : Fin 2) : |torusPairsDisk z i| < 1 / 2 :=
  (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusPairsDisk z) i).trans_lt (compressed_norm z)

/-- The whole signed footprint fits inside the actual chart of slot 0|3
(X 500–504, 535–536). -/
theorem slotPolar_mem (s : I) (p : Tube) : slotPolar s p ∈ KnotBar.slotZeroThreeChart.target := by
  rw [KnotBar.slotZeroThreeChart_target]
  have hs := s.property
  have hd := abs_lt.mp (coord_bound p.2 0)
  have hv := abs_lt.mp (coord_bound p.2 1)
  change (3 < ‖(slotPolar s p).1‖ ∧ ‖(slotPolar s p).1‖ < 5) ∧
    0 < ‖(slotPolar s p).2‖ ∧ ‖(slotPolar s p).2‖ < 1 / 2
  simp only [slotPolar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs,
    abs_of_pos (show 0 < 4 + (2 / 5 - torusPairsDisk p.2 0) / 2 by linarith [hs.2]),
    abs_of_pos (show 0 < 7 / 16 - 3 * (s : ℝ) / 16 - torusPairsDisk p.2 1 / 16 by linarith [hs.2])]
  exact ⟨⟨by linarith, by linarith⟩, by linarith [hs.2], by linarith [hs.1]⟩

/-- The endpoint in the page atlas, before its push-off into the positive
bank (X 486–490, 535–536, 8169–8171). -/
def atSlot (s : I) (p : Tube) : KnotBar.OSpace := KnotBar.slotZeroThreeChart.symm (slotPolar s p)

/-- Reading the endpoint back recovers both radii and both phases. In
particular the shear of the seam-3 orbit has not acted on the normal
coordinates (X 535–536, 701–712). -/
theorem read_atSlot (s : I) (p : Tube) : KnotBar.slotZeroThreeChart (atSlot s p) = slotPolar s p :=
  KnotBar.slotZeroThreeChart.right_inv (slotPolar_mem s p)

/-- On the whole moving tube the inverse radial coordinates recover both
compressed normal coordinates and the angular coordinates recover the
original torus point. The signed normal germ and the joining arc can be
read in this one chart at every push-off time (X 8106–8113, 8164–8171). -/
theorem slot_readback (s : I) (p : Tube) :
    let q := KnotBar.slotZeroThreeChart (atSlot s p)
    (2 / 5 - 2 * (‖q.1‖ - 4), 7 - 3 * (s : ℝ) - 16 * ‖q.2‖) =
      (torusPairsDisk p.2 0, torusPairsDisk p.2 1) ∧
    q.1 / (‖q.1‖ : ℂ) = (p.1.1 : ℂ) ∧ q.2 / (‖q.2‖ : ℂ) = (p.1.2 : ℂ) := by
  have hd := abs_lt.mp (coord_bound p.2 0)
  have hv := abs_lt.mp (coord_bound p.2 1)
  have hr : 0 < 4 + (2 / 5 - torusPairsDisk p.2 0) / 2 := by linarith
  have ht : 0 < 7 / 16 - 3 * (s : ℝ) / 16 - torusPairsDisk p.2 1 / 16 := by
    linarith [s.property.2]
  simp only [read_atSlot, slotPolar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, abs_of_pos ht, Prod.mk.injEq]
  have phase (r : ℝ) (h : 0 < r) (u : ℂ) : (r : ℂ) * u / r = u := by
    rw [mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]
  exact ⟨⟨by ring, by ring⟩, phase _ hr _, phase _ ht _⟩

/-- The positive push-off of the exchanged A-end chart, including the
cooriented cut and seam and the chosen centers of the two small disks
(X 486–490, 665–666, 701–712). -/
structure SlotBlock03 {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂) where
  /-- Product tube at the pushed-in slot. -/
  slot : TorusCap K.X
  /-- Placement of the slot block on the polygon bank. -/
  push : (⟨KnotBar.slotZeroThreeChart.source, KnotBar.slotZeroThreeChart.open_source⟩ :
    TopologicalSpace.Opens KnotBar.OSpace) → K.X
  push_injective : Function.Injective push
  push_regular : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ push
  /-- Seam depth increases from bank 0 to bank 3. -/
  seam : K.cutY.Seam
  /-- The two physical levels in this coordinate block, allowing positive
  reparametrization of both defining functions. -/
  cut_level : ∀ q, SignType.sign (K.cutY.f (push q)) =
    SignType.sign (7 / 16 - ‖(KnotBar.slotZeroThreeChart q.val).2‖)
  seam_level : ∀ q, K.cutY.f (push q) = 0 → SignType.sign (seam.g (push q)) =
    SignType.sign (‖(KnotBar.slotZeroThreeChart q.val).1‖ - 4)
  slot_mark : ∀ p, (tube slot).val p =
    push ⟨atSlot 1 p, KnotBar.slotZeroThreeChart.map_target (slotPolar_mem 1 p)⟩
  /-- Center of the mouth in cap and slot product coordinates. -/
  capMouth : E2
  /-- Center of the same annular disk in the pushed-in slot coordinates. -/
  slotMouth : E2
  cap_radius : ‖capMouth‖ = 3 / 2
  slot_radius : ‖slotMouth‖ ≤ 1 / 4

/-- A placed slot and its framed transition on the common annular disk,
before applying a coefficient functor (X 486–490, 665–666, 701–712). -/
structure Collar03 {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂) extends SlotBlock03 K where
  overlap : ∀ p : Tube, (K.cap 0).ι (p.1, affine capMouth 1 (torusPairsDisk p.2)) =
    slot.ι (p.1, affine slotMouth 1 (torusPairsDisk p.2))

/-- Construct the framed overlap using the four-cap attachment. The two
markings are local coordinate readings into the common glued space. The
gluing law compares the whole angular and normal footprint, with its
original framing (X 486–490, 701–712, 8164–8171). -/
def Collar03.ofAttachment {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (B : SlotBlock03 K)
    {W : Type} [TopologicalSpace W] [Nonempty W] (A : Fin 4 → Collar W)
    (place : C(AttachedFour A, K.X))
    (cap : ∀ p : Tube, (K.cap 0).ι (p.1, affine B.capMouth 1 (torusPairsDisk p.2)) =
      place (includeCap A 0 (mouthPoint B.capMouth B.cap_radius p)))
    (slot : ∀ p : Tube, B.slot.ι (p.1, affine B.slotMouth 1 (torusPairsDisk p.2)) =
      place (includeExterior A ((A 0).chart.symm (mouthPoint B.capMouth B.cap_radius p)))) :
    Collar03 K where
  toSlotBlock03 := B
  overlap p := (cap p).trans
    ((congrArg place (mouth_in_exterior A B.capMouth B.cap_radius p)).trans (slot p).symm)

/-- Read the terminal slot disk back in the uncompressed parameter of the
pushed-in exchanged A-end block (X 486–490, 535–536, 8169–8171). -/
def SlotBlock03.mouthParameter {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    (B : SlotBlock03 K) (p : Tube) : Tube :=
  (p.1, torusPairsDisk.symm (affine B.slotMouth 1 (torusPairsDisk p.2)))

private theorem slotMouth_mem {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    (B : SlotBlock03 K) (p : Tube) :
    affine B.slotMouth 1 (torusPairsDisk p.2) ∈ torusPairsDisk.target := by
  rw [torusPairsDisk, OpenPartialHomeomorph.univBall_target _ (by norm_num : (0 : ℝ) < 1 / 2)]
  apply mem_ball_zero_iff.mpr
  have h := norm_add_le B.slotMouth (scale 1 • torusPairsDisk p.2)
  simp only [affine, one_smul, norm_smul, show scale 1 = 1 / 8 by norm_num [scale]] at *
  norm_num at h
  linarith [B.slot_radius, compressed_norm p.2]

/-- The slot tube marking on the terminal disk follows from the pushed-in
chart at time one, including both normal coordinates (X 8169–8171). -/
theorem SlotBlock03.slot_mouth {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (B : SlotBlock03 K)
    (p : Tube) : B.slot.ι (p.1, affine B.slotMouth 1 (torusPairsDisk p.2)) =
      B.push ⟨atSlot 1 (B.mouthParameter p), KnotBar.slotZeroThreeChart.map_target
        (slotPolar_mem 1 (B.mouthParameter p))⟩ :=
  (congrArg (fun z => B.slot.ι (p.1, z)) (torusPairsDisk.right_inv (slotMouth_mem B p)).symm).trans
    (B.slot_mark (B.mouthParameter p))

/-- Read the cap and the slot separately in the four-cap attachment. The
sphere marking calibrates radius one to the closed half-radius cap. The
exterior strip is read solely in W, before applying its inclusion. The
pushed-in A-end chart places that same strip into the marked sphere
(X 486–490, 701–712, 8164–8171). -/
def Collar03.ofExteriorChart {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (B : SlotBlock03 K)
    {W : Type} [TopologicalSpace W] [Nonempty W] (A : Fin 4 → Collar W)
    (place : AttachedFour A ≃ₜ K.X)
    (capChart : ∀ (q : Tube) (hq : ‖q.2‖ < 2),
      (K.cap 0).ι q = place (includeCap A 0 (capCoordinate q hq)))
    (strip : Tube → W) (inside : ∀ p, strip p ∈ (A 0).chart.source)
    (coordinates : ∀ p, (A 0).chart (strip p) = mouthPoint B.capMouth B.cap_radius p)
    (placed : ∀ p, B.push ⟨atSlot 1 (B.mouthParameter p),
      KnotBar.slotZeroThreeChart.map_target (slotPolar_mem 1 (B.mouthParameter p))⟩ =
      place (includeExterior A (strip p))) : Collar03 K :=
  .ofAttachment B A place.toContinuousMap
    (fun p => capChart (p.1, affine B.capMouth 1 (torusPairsDisk p.2))
      (at_mouth B.capMouth p.2 B.cap_radius).2)
    (fun p => (B.slot_mouth p).trans ((placed p).trans (congrArg (fun w => place (includeExterior A w))
      (((A 0).chart.left_inv (inside p)).symm.trans (congrArg (A 0).chart.symm (coordinates p))))))

/-- Position in the actual exchanged slot during the positive push-off. -/
def Collar03.track {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) (s : I) (p : Tube) :
    K.X := C.push ⟨atSlot s p, KnotBar.slotZeroThreeChart.map_target (slotPolar_mem s p)⟩

/-- The positive push-off is a continuous family of actual product charts
in the sphere, all with the inverse readings of `slot_readback`
(X 486–490, 8106–8113). -/
theorem Collar03.continuous_track {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) :
    Continuous (Function.uncurry C.track) := by
  have hd : Continuous (fun z : I × Tube => torusPairsDisk z.2.2) :=
    torusPairsDisk.continuousOn.comp_continuous (continuous_snd.comp continuous_snd)
      (fun _ => by simp [torusPairsDisk])
  have h : Continuous (Function.uncurry slotPolar) := by
    unfold Function.uncurry slotPolar
    fun_prop
  exact C.push_regular.contMDiff.continuous.comp
    ((KnotBar.slotZeroThreeChart.symm.continuousOn.comp_continuous h
      (fun z => slotPolar_mem z.1 z.2)).subtype_mk _)

/-- Every time slice is injective, all the way to the original face. The
inverse reads both signed coordinates and both phases (X 8106–8113). -/
theorem Collar03.track_injective {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K)
    (s : I) : Function.Injective (C.track s) := by
  intro a b eq
  have h := congrArg (fun q => KnotBar.slotZeroThreeChart q.val) (C.push_injective eq)
  change KnotBar.slotZeroThreeChart (atSlot s a) = KnotBar.slotZeroThreeChart (atSlot s b) at h
  have ha := slot_readback s a
  have hb := slot_readback s b
  dsimp only at ha hb
  rw [h] at ha
  refine Prod.ext (Prod.ext (Subtype.ext (ha.2.1.symm.trans hb.2.1))
    (Subtype.ext (ha.2.2.symm.trans hb.2.2))) ?_
  apply torusPairsDisk.injOn (by simp [torusPairsDisk]) (by simp [torusPairsDisk])
  have coord := ha.1.symm.trans hb.1
  ext i
  fin_cases i
  · exact congrArg Prod.fst coord
  · exact congrArg Prod.snd coord

private theorem compressed_axis (a : ℝ) : torusPairsDisk (!₂[a, 0] : E2) =
    ((1 / 2 : ℝ) * (Real.sqrt (1 + a ^ 2))⁻¹) • (!₂[a, 0] : E2) := by
  simp [torusPairsDisk, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall_apply,
    smul_smul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem axis_radii (s : I) (u : Torus) (a : ℝ) :
    let p : Tube := (u, !₂[a, 0])
    ‖(slotPolar s p).1‖ = 4 + (2 / 5 - torusPairsDisk p.2 0) / 2 ∧
      ‖(slotPolar s p).2‖ = 7 / 16 - 3 * (s : ℝ) / 16 := by
  have hx := abs_lt.mp (coord_bound (!₂[a, 0] : E2) 0)
  have hy : torusPairsDisk (!₂[a, 0] : E2) 1 = 0 := by simp [compressed_axis]
  simp only [slotPolar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    hy, zero_div, sub_zero, abs_of_pos (show 0 < 4 + (2 / 5 - torusPairsDisk !₂[a, 0] 0) / 2 by
      linarith), abs_of_pos (show 0 < 7 / 16 - 3 * (s : ℝ) / 16 by linarith [s.property.2]),
    and_self]

/-- In the original slot both sheets start on Y. Increasing push-off
time moves them strictly into the positive bank, with no crossing of Y
after the start (X 486–490, 8106–8113, 8169–8171). -/
theorem Collar03.track_height {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K)
    (s : I) (u : Torus) (a : ℝ) :
    SignType.sign (K.cutY.f (C.track s (u, !₂[a, 0]))) = SignType.sign (s : ℝ) := by
  rw [Collar03.track, C.cut_level, read_atSlot, (axis_radii s u a).2]
  rcases s.property.1.eq_or_lt with h | h
  · simp [← h]
  · exact (sign_pos (by linarith)).trans (sign_pos h).symm

private theorem centers_straddle :
    torusPairsDisk (!₂[1, 0] : E2) 0 < 2 / 5 ∧ 2 / 5 < torusPairsDisk (!₂[2, 0] : E2) 0 := by
  norm_num [compressed_axis]
  constructor <;> field_simp <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]

/-- Read the two original sheet centers on the actual cut. In the
increasing depth convention the odd (negative) sheet is on the larger
bank, and the even (positive) sheet on the smaller bank (X 8106–8113).
The midpoint lies strictly between their compressed abscissas. -/
theorem Collar03.signed_banks {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K)
    (u : Torus) :
    0 < C.seam.g (C.track 0 (u, !₂[1, 0])) ∧ C.seam.g (C.track 0 (u, !₂[2, 0])) < 0 := by
  have depth (a : ℝ) : SignType.sign (C.seam.g (C.track 0 (u, !₂[a, 0]))) =
      SignType.sign (4 + (2 / 5 - torusPairsDisk (!₂[a, 0] : E2) 0) / 2 - 4) := by
    have hy := (sign_eq_zero_iff.mp ((C.track_height 0 u a).trans sign_zero))
    rw [Collar03.track, C.seam_level _ hy, read_atSlot, (axis_radii 0 u a).1]
  exact ⟨sign_eq_one_iff.mp ((depth 1).trans (sign_pos (by linarith [centers_straddle.1]))),
    sign_eq_neg_one_iff.mp ((depth 2).trans (sign_neg (by linarith [centers_straddle.2])))⟩

/-- The slot leg stays in the actual marked A-end block for its entire
duration, including both signed normal germs (X 486–490, 8169–8171). -/
theorem slot_track_read {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) (s : I) (p : Tube) :
    ∃ q : Tube, C.track 1 q = (radial C.slot C.slotMouth s).val p := by
  let w := affine C.slotMouth s (torusPairsDisk p.2)
  have hw : w ∈ torusPairsDisk.target := by
    rw [torusPairsDisk, OpenPartialHomeomorph.univBall_target _ (by norm_num : (0 : ℝ) < 1 / 2)]
    apply mem_ball_zero_iff.mpr
    have bound := norm_add_le ((s : ℝ) • C.slotMouth) (scale s • torusPairsDisk p.2)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg s.property.1, abs_of_pos (scale_pos s)] at bound
    have small := mul_lt_mul_of_pos_left (compressed_norm p.2) (scale_pos s)
    have center := mul_le_mul_of_nonneg_left C.slot_radius s.property.1
    change ‖(s : ℝ) • C.slotMouth + scale s • torusPairsDisk p.2‖ < 1 / 2
    unfold scale at *
    linarith [s.property.1]
  obtain ⟨q, _, hq⟩ := torusPairsDisk.surjOn hw
  have he := C.slot_mark (p.1, q)
  change C.slot.ι (p.1, torusPairsDisk q) = _ at he
  exact ⟨(p.1, q), he.symm.trans (congrArg (fun z => C.slot.ι (p.1, z)) hq)⟩

/-- At the end of the push-off the whole marked slot disk lies strictly
in the positive bank, including the joining rectangles (X 8164–8171). -/
theorem Collar03.slot_pos {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) (p : Tube) :
    0 < K.cutY.f ((tube C.slot).val p) := by
  rw [C.slot_mark]
  apply sign_eq_one_iff.mp
  rw [C.cut_level, read_atSlot]
  have hv := abs_lt.mp (coord_bound p.2 1)
  simp only [slotPolar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    show ((1 : I) : ℝ) = 1 from rfl, mul_one]
  rw [abs_of_pos (by linarith : 0 < 7 / 16 - 3 / 16 - torusPairsDisk p.2 1 / 16)]
  exact sign_pos (by linarith)

/-- The radial return leg stays within this positive disk at every time. -/
theorem Collar03.radial_pos {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K)
    (s : I) (p : Tube) : 0 < K.cutY.f ((tube (movingCap C.slot C.slotMouth s)).val p) := by
  obtain ⟨q, hq⟩ := slot_track_read C s p
  change 0 < K.cutY.f ((radial C.slot C.slotMouth s).val p)
  rw [← hq]
  exact lt_of_lt_of_eq (C.slot_pos q) (congrArg _ (C.slot_mark q))

/-- Framed tubes which miss the prescribed cut on its positive side. -/
abbrev PositiveTubes {X : ClosedSmooth4} (cut : Cut X) :=
  {f : Tubes X // ∀ p, 0 < cut.f (f.val p)}

/-- The marked cap tube as a placement on the positive bank. -/
def positive {X : ClosedSmooth4} (cut : Cut X) (c : TorusCap X)
    (h : ∀ p, 0 < cut.f ((tube c).val p)) : PositiveTubes cut := ⟨tube c, h⟩

/-- The radial isotopy restricted to the positive bank. -/
def radialPos {X : ClosedSmooth4} (cut : Cut X) (c : TorusCap X)
    (b : E2) (start : ∀ p, 0 < cut.f ((tube c).val p))
    (h : ∀ (s : I) p, 0 < cut.f ((tube (movingCap c b s)).val p)) :
    Path (positive cut c start) (positive cut (movingCap c b 1) (h 1)) where
  toFun s := positive cut (movingCap c b s) (h s)
  continuous_toFun := (radial c b).continuous.subtype_mk _
  source' := Subtype.ext (radial c b).source
  target' := rfl

/-- Paste the two explicit product-chart motions along the common open
tube. No isotopy or operator square is a field of the collar
(X 486–490, 701–712, 8169–8171). -/
def toSlot {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) :
    Path (positive K.cutY (K.cap 0) (fun _ => K.cap_pos 0 _)) (positive K.cutY C.slot C.slot_pos) :=
  (radialPos K.cutY (K.cap 0) C.capMouth
    (fun _ => K.cap_pos 0 _) (fun _ _ => K.cap_pos 0 _)).trans
    ((radialPos K.cutY C.slot C.slotMouth C.slot_pos C.radial_pos).symm.cast
      (Subtype.ext (Subtype.ext (ContinuousMap.ext C.overlap))) rfl)

/-- The original cut tube before pushing the two centers off the face. -/
def Collar03.faceTube {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) : C(Tube, K.X) :=
  ⟨C.track 0, C.continuous_track.comp (continuous_const.prodMk continuous_id)⟩

/-- Join the positive framed slide to the original slot on Y by reversing
its explicit push-off. The original centers and banks are read by
`track_height` and `signed_banks` (X 8106–8113, 8169–8171). -/
def Collar03.toFace {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) :
    Path (tube (K.cap 0)).val C.faceTube := by
  let placement : PositiveTubes K.cutY → C(Tube, K.X) := fun a => a.val.val
  let m (s : I) : C(Tube, K.X) := ⟨C.track s,
    C.continuous_track.comp (continuous_const.prodMk continuous_id)⟩
  let push : Path C.faceTube (tube C.slot).val :=
    ⟨⟨m, ContinuousMap.continuous_of_continuous_uncurry _ C.continuous_track⟩,
      rfl, ContinuousMap.ext fun p => (C.slot_mark p).symm⟩
  exact ((toSlot C).map (show Continuous placement from
    continuous_subtypeVal.comp continuous_subtypeVal)).trans push.symm

/-- A jointly smooth track of parametrized tubes on the positive bank.
A real extension is needed only for smoothness at the ends. Restrictions
to the unit interval are injective local diffeomorphisms at every time. -/
def SmoothMotion {X : ClosedSmooth4} {cut : Cut X} (a b : PositiveTubes cut) : Prop :=
  ∃ (p : Path a b) (f : ℝ × Tube → X),
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓣) (𝓡 4) ∞ f ∧ ∀ s : I, ∀ z, (p s).val.val z = f (s, z)

/-- Components generated by smooth framed motions in the positive bank.
An exterior evaluation can therefore keep the other cut fixed
(X 8164–8171). -/
abbrev SmoothComponent {X : ClosedSmooth4} (cut : Cut X) := Quot (@SmoothMotion X cut)

private theorem radial_smooth {X : ClosedSmooth4} (cut : Cut X) (c : TorusCap X)
    (b : E2) (start : ∀ p, 0 < cut.f ((tube c).val p))
    (h : ∀ (s : I) p, 0 < cut.f ((tube (movingCap c b s)).val p)) :
    SmoothMotion (positive cut c start) (positive cut (movingCap c b 1) (h 1)) :=
  ⟨radialPos cut c b start h, fun z => c.ι (z.2.1, affine b z.1 (torusPairsDisk z.2.2)),
    c.smooth.comp ((contMDiff_fst.comp contMDiff_snd).prodMk (by
      have h : ContDiff ℝ ∞ (fun z : ℝ × E2 => affine b z.1 (torusPairsDisk z.2)) := by
        have hd : ContDiff ℝ ∞ (fun z : ℝ × E2 => torusPairsDisk z.2) :=
          OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd
        unfold affine scale
        fun_prop
      exact h.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))),
    fun _ _ => rfl⟩

/-- The positive-bank slide gives the same component even using *jointly
smooth* families of parametrized frames as the generating relation. At the
annular mouth both normal charts agree on the entire disk (X 8169–8171). -/
theorem component_toSlot {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} (C : Collar03 K) :
    Quot.mk SmoothMotion (positive K.cutY (K.cap 0) (fun _ => K.cap_pos 0 _)) =
      Quot.mk SmoothMotion (positive K.cutY C.slot C.slot_pos) :=
  (Quot.sound (radial_smooth K.cutY (K.cap 0) C.capMouth
    (fun _ => K.cap_pos 0 _) (fun _ _ => K.cap_pos 0 _))).trans
    ((congrArg (Quot.mk SmoothMotion)
      (Subtype.ext (Subtype.ext (ContinuousMap.ext C.overlap)))).trans
      (Quot.sound (radial_smooth K.cutY C.slot C.slotMouth C.slot_pos C.radial_pos)).symm)


end ExoticS4.SeamVolume.CapSlide
