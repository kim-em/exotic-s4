module

public import ExoticS4.Lib.Gluing.ApertureCollarUnitalization
public import ExoticS4.Lib.Gluing.ProperApertureSubstitution
public import TauCeti.Topology.PathSpace.Moore

/-!
# Product collars of one marked aperture

Starting at the physical input sphere of a fixed aperture, the wall moves
inward in its product annulus. Consecutive collar lengths add and use the
same intermediate marked sphere. At length zero only the formal collar is
used (F 223–228, 326–338).
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff NNReal Simplicial Topology unitInterval

namespace ExoticS4.CutTangle.Aperture

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {t : CutTangle cut T} (a : Aperture o t)

/-- The radius in the input chart as a function of inward collar coordinate
(F 326–338). -/
def collarRadius (s : ℝ) : ℝ :=
  (1 + 1 / (2 * (1 + s))) / 3

@[fun_prop]
theorem continuous_collarRadius_nnreal : Continuous (fun s : ℝ≥0 ↦ collarRadius s) := by
  unfold collarRadius
  have h (s : ℝ≥0) : 2 * (1 + (s : ℝ)) ≠ 0 := (by positivity : 0 < 2 * (1 + (s : ℝ))).ne'
  exact (continuous_const.add (continuous_const.div (by fun_prop) h)).div_const _

/-- The original product annulus reparametrized inward from its marked sphere.
The wall approaches the lower radius of the annulus as the length grows
(F 326–337). -/
def collarWall (l : ℝ≥0) : I :=
  ⟨1 / (2 * (1 + (l : ℝ))), by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + (l : ℝ)))).2
      linarith [l.property]⟩

@[simp]
theorem collarWall_zero : collarWall 0 = ⟨1 / 2, by norm_num⟩ :=
  Subtype.ext (by norm_num [collarWall])

@[fun_prop]
theorem continuous_collarWall : Continuous collarWall := by
  apply Continuous.subtype_mk
  exact continuous_const.div (by fun_prop) (fun l ↦ by positivity)

theorem strictAnti_collarWall : StrictAnti collarWall := by
  intro l r h
  exact one_div_lt_one_div_of_lt (by positivity) (by
    linarith [show (l : ℝ) < (r : ℝ) from h])

/-- The concentric closed input in the original aperture chart
(F 313–324, 326–337). -/
def collarBall (s : ℝ≥0) : Set X :=
  a.chart '' {z | z 0 = 0 ∧ ‖z‖ ≤ collarRadius s}

@[simp] theorem collarBall_zero : a.collarBall 0 = a.closedInput := by
  have h : collarRadius (0 : ℝ≥0) = 1 / 2 := by norm_num [collarRadius]
  rw [collarBall, h, closedInput]

/-- A positive collar inserts the entire smaller closed ball in the open
larger ball, even when the signed configuration is empty (F 326–338). -/
theorem collarBall_subset_interior {s r : ℝ≥0} (hsr : s < r) :
    a.collarBall r ⊆ a.chart '' {z | z 0 = 0 ∧ ‖z‖ < collarRadius s} := by
  have hr := strictAnti_collarWall hsr
  have h : collarRadius r < collarRadius s := by
    change (collarWall r).val < (collarWall s).val at hr
    unfold collarRadius
    linarith [show (collarWall r).val = 1 / (2 * (1 + (r : ℝ))) from rfl,
      show (collarWall s).val = 1 / (2 * (1 + (s : ℝ))) from rfl]
  exact image_mono (fun _ hz ↦ ⟨hz.1, hz.2.trans_lt h⟩)

private def shellCoordinate (p : I × Direction) : E4 :=
  ((1 + (p.1 : ℝ)) / 3) • p.2.val

private theorem norm_shellCoordinate (p : I × Direction) :
    ‖shellCoordinate p‖ = (1 + (p.1 : ℝ)) / 3 := by
  rw [shellCoordinate, norm_smul, p.2.property.2, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [p.1.property.1])]

private theorem shellCoordinate_mem (p : I × Direction) :
    shellCoordinate p ∈ closedBall (0 : E4) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_shellCoordinate]
  linarith [p.1.property.2]

private theorem shellCoordinate_injective : Injective shellCoordinate := by
  intro p q h
  have hs : p.1 = q.1 := by
    apply Subtype.ext
    linarith [congrArg norm h, norm_shellCoordinate p, norm_shellCoordinate q]
  refine Prod.ext hs (Subtype.ext ?_)
  apply smul_right_injective E4 (show (1 + (p.1 : ℝ)) / 3 ≠ 0 from by linarith [p.1.property.1])
  simpa only [shellCoordinate, hs] using h

/-- The physical shell is continuous in both the moving radial coordinate and
the original marked directions (F 319–324, 330–337). -/
theorem continuous_shell : Continuous (fun p : I × Direction ↦ a.shell p.1 p.2) := by
  have hc : ContinuousOn a.chart (closedBall (0 : E4) 1) := a.oriented.continuousOn
  have hs : Continuous shellCoordinate := by unfold shellCoordinate; fun_prop
  apply Continuous.subtype_mk
  simp only [a.shell_eq]
  change Continuous (a.chart ∘ shellCoordinate)
  exact hc.comp_continuous hs shellCoordinate_mem

/-- The actual product shell separates all distinct radii and angular markings
(F 313–324, 326–338). -/
theorem injective_shell : Injective (fun p : I × Direction ↦ a.shell p.1 p.2) := by
  obtain ⟨U, _, hU, hchart, _⟩ := a.oriented
  intro p q h
  exact shellCoordinate_injective (hchart (hU (shellCoordinate_mem p))
    (hU (shellCoordinate_mem q))
    (by simpa only [a.shell_eq, shellCoordinate] using congrArg Subtype.val h))

/-- The marked sphere at a given wall parameter, with the same angular
coordinates at all lengths (F 326–338). -/
def collarSphere (s : ℝ≥0) (u : Direction) : cut.Face :=
  a.shell (collarWall s) u

/-- The wall uses the indicated physical radius in the actual input chart
(F 313–324, 326–338). -/
theorem collarSphere_eq (s : ℝ≥0) (u : Direction) :
    (a.collarSphere s u).val = a.chart (collarRadius s • u.val) :=
  a.shell_eq _ _

/-- The collar at length zero has exactly the boundary marking used in the
one-aperture sewing comparison (F 326–338, 943–947). -/
@[simp] theorem collarSphere_zero (u : Direction) :
    a.collarSphere 0 u = a.pieceInclusion true (spherePoint u) :=
  (congrArg (fun r ↦ a.shell r u) collarWall_zero).trans (a.spherePoint_agrees u).symm

/-- Radial motion fixes the defining normal equation, the collapse and the
entire path trivializing the Thom cocycle (F 223–228, 330–337). -/
theorem collarSphere_marking (s r : ℝ≥0) (u : Direction) :
    t.surface.f (a.collarSphere s u) = t.surface.f (a.collarSphere r u) ∧
    t.lift.collapse (a.collarSphere s u) = t.lift.collapse (a.collarSphere r u) ∧
    ∀ v, t.lift.path (v, a.collarSphere s u) = t.lift.path (v, a.collarSphere r u) :=
  ⟨(a.normal _ _).trans (a.normal _ _).symm,
    (a.collapse _ _).trans (a.collapse _ _).symm,
    fun v ↦ (a.path _ _ v).trans (a.path _ _ v).symm⟩

/-- The radial collar of length `l` starting at the wall `s`, in each angular
direction. The path is stopped at its inner wall (F 326–338). -/
def productCollar (s l : ℝ≥0) (u : Direction) : MoorePath cut.Face where
  toFun r := a.collarSphere (s + min r l) u
  continuous_toFun := by
    exact a.continuous_shell.comp (show Continuous (fun r ↦ (collarWall (s + min r l), u)) from
      by fun_prop)
  length := l
  apply_of_length_le' r hr := by simp [min_eq_right hr]

@[simp] theorem productCollar_source (s l : ℝ≥0) (u : Direction) :
    (a.productCollar s l u).source = a.collarSphere s u := by
  rw [MoorePath.source_def]
  change a.collarSphere (s + min 0 l) u = _
  rw [min_eq_left zero_le, add_zero]

@[simp] theorem productCollar_target (s l : ℝ≥0) (u : Direction) :
    (a.productCollar s l u).target = a.collarSphere (s + l) u := by
  rw [MoorePath.target_def]
  change a.collarSphere (s + min l l) u = _
  rw [min_self]

/-- The lengths and the physical radial paths vary continuously together,
including at the zero-length collar (F 330–338). -/
theorem continuous_productCollar :
    Continuous (fun p : ℝ≥0 × ℝ≥0 × Direction ↦ a.productCollar p.1 p.2.1 p.2.2) := by
  rw [MoorePath.continuous_iff]
  refine ⟨continuous_fst.comp continuous_snd, ?_⟩
  exact a.continuous_shell.comp (show Continuous
    (fun p : (ℝ≥0 × ℝ≥0 × Direction) × ℝ≥0 ↦
      (collarWall (p.1.1 + min p.2 p.1.2.1), p.1.2.2)) from by fun_prop)

/-- Consecutive marked product collars compose to the collar of summed length,
with the original marking at the intermediate wall (F 330–338). -/
theorem productCollar_trans (s l m : ℝ≥0) (u : Direction) :
    (a.productCollar s l u).trans (a.productCollar (s + l) m u) (by simp) =
      a.productCollar s (l + m) u := by
  refine MoorePath.ext (by rw [MoorePath.length_trans]; rfl) ?_
  intro r
  by_cases hr : r ≤ l
  · rw [MoorePath.trans_apply_of_le _ _ _ hr]
    change a.collarSphere (s + min r l) u = a.collarSphere (s + min r (l + m)) u
    rw [min_eq_left hr, min_eq_left (hr.trans le_self_add)]
  · rw [MoorePath.trans_apply_of_length_le _ _ _ (le_of_not_ge hr)]
    change a.collarSphere (s + l + min (r - l) m) u =
      a.collarSphere (s + min r (l + m)) u
    rw [add_assoc, add_min, add_tsub_cancel_of_le (le_of_not_ge hr)]

/-- The zero-length collar is the formal constant unit at the marked sphere
(F 326–338). -/
@[simp] theorem productCollar_zero (s : ℝ≥0) (u : Direction) :
    a.productCollar s 0 u = MoorePath.refl (a.collarSphere s u) :=
  MoorePath.ext (by rw [MoorePath.length_refl]; rfl) (fun r ↦ by
    rw [MoorePath.refl_apply]
    change a.collarSphere (s + min r 0) u = _
    rw [min_eq_right zero_le, add_zero])

/-- At positive length the parametrized signed strands are embedded between
distinct marked walls. The statement uses all signed directions at once
(F 313–324, 326–338). -/
theorem injective_productCollar_strands (s : ℝ≥0) (l : ApertureCollar.PositiveLength) :
    Injective (fun p : I × Fin (2 * a.pairs) ↦
      a.collarSphere (s + NNReal.mk (p.1 : ℝ) p.1.property.1 * l.val)
        (a.ends p.2)) := by
  intro p q h
  have he := a.injective_shell
    (a₁ := (collarWall (s + NNReal.mk p.1.val p.1.property.1 * l.val), a.ends p.2))
    (a₂ := (collarWall (s + NNReal.mk q.1.val q.1.property.1 * l.val), a.ends q.2)) h
  have hr := strictAnti_collarWall.injective (congrArg Prod.fst he)
  refine Prod.ext (Subtype.ext ?_) (a.ends.injective (congrArg Prod.snd he))
  have he := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hr
  push_cast at he
  exact (mul_left_inj' (by exact_mod_cast l.property.ne' : (l.val : ℝ) ≠ 0)).mp
    (add_left_cancel he)

/-- The positive collar embeds all of the signed strands in the physical
cutting face (F 313–324, 326–338). -/
theorem isEmbedding_productCollar_strands (s : ℝ≥0)
    (l : ApertureCollar.PositiveLength) :
    Topology.IsEmbedding (fun p : I × Fin (2 * a.pairs) ↦
      a.collarSphere (s + NNReal.mk (p.1 : ℝ) p.1.property.1 * l.val) (a.ends p.2)) := by
  have hw : Continuous (fun p : I × Fin (2 * a.pairs) ↦
      collarWall (s + NNReal.mk (p.1 : ℝ) p.1.property.1 * l.val)) := by fun_prop
  have he : Continuous (fun p : I × Fin (2 * a.pairs) ↦ a.ends p.2) :=
    (continuous_of_discreteTopology : Continuous a.ends).comp continuous_snd
  exact ((a.continuous_shell.comp (hw.prodMk he)).isClosedEmbedding
    (a.injective_productCollar_strands s l)).isEmbedding

/-- The signed strands are exactly the part of the lifted sheet in the
physical annular strip, including its prescribed walls (F 223–228, 313–324). -/
theorem range_productCollar_strands (s l : ℝ≥0) :
    range (fun p : I × Fin (2 * a.pairs) ↦
      a.collarSphere (s + NNReal.mk (p.1 : ℝ) p.1.property.1 * l) (a.ends p.2)) =
    t.surface.carrier ∩ range (fun p : I × Direction ↦
      a.collarSphere (s + NNReal.mk (p.1 : ℝ) p.1.property.1 * l) p.2) := by
  ext x
  constructor
  · rintro ⟨⟨r, i⟩, rfl⟩
    exact ⟨(a.strands _ _).2 (mem_range_self i), ⟨(r, a.ends i), rfl⟩⟩
  · rintro ⟨hx, ⟨⟨r, u⟩, rfl⟩⟩
    obtain ⟨i, rfl⟩ := (a.strands _ _).1 hx
    exact ⟨(r, i), rfl⟩

section Simultaneous

variable {ι : Type} (apertures : ι → Aperture o t) (start : ι → ℝ≥0)

/-- Simultaneous input and output collars in their respective product annuli,
with the original direction on each wall (F 330–338). -/
def collarPaths : C(ι → ℝ≥0, ι → Direction → MoorePath cut.Face) :=
  ⟨fun l i u ↦ (apertures i).productCollar (start i) (l i) u, by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro u
    have hp : Continuous (fun l : ι → ℝ≥0 ↦ (start i, l i, u)) :=
      continuous_const.prodMk ((continuous_apply i).prodMk continuous_const)
    exact (apertures i).continuous_productCollar.comp hp⟩

local notation "allCollars" => collarPaths apertures start
local notation "positivePaths" =>
  ContinuousMap.comp allCollars (ContinuousMap.HomotopyEquiv.toFun
    (ApertureCollar.simultaneousLengths ι))

/-- The positive component of the local homotopy pushout consists of the
physical product collars. The specialization keeps every angular direction
on the input and output walls (F 330–338). -/
def standardCompressions : C(ι → ApertureCollar.PositiveLength, Set.range positivePaths) :=
  ⟨fun l ↦ ⟨positivePaths l, mem_range_self l⟩, (positivePaths).continuous.subtype_mk _⟩

/-- The homotopy pushout maps to the marked physical collars at positive
length and to the formal Moore units at length zero (F 326–338). -/
def adjoinedCollarPaths :
    C(ApertureCollar.Adjoined (standardCompressions apertures start),
      ι → Direction → MoorePath cut.Face) :=
  ApertureCollar.desc (standardCompressions apertures start)
    ⟨Subtype.val, continuous_subtypeVal⟩ allCollars (fun _ ↦ rfl)

/-- Each formal collar coordinate gives the corresponding marked radial
collar. The formula also holds in mixed positive and zero coordinates
(F 326–338). -/
theorem adjoinedCollarPaths_collars (l : ι → ℝ≥0) (i : ι) (u : Direction) :
    adjoinedCollarPaths apertures start
        (ApertureCollar.collars (standardCompressions apertures start) l) i u =
      (apertures i).productCollar (start i) (l i) u := by
  exact congrArg (fun f : ι → Direction → MoorePath cut.Face ↦ f i u)
    (ApertureCollar.desc_collars (standardCompressions apertures start)
      ⟨Subtype.val, continuous_subtypeVal⟩ allCollars (fun _ ↦ rfl) l)

end Simultaneous

end ExoticS4.CutTangle.Aperture

namespace ExoticS4.FaceExteriorSubstitution

open CategoryTheory CutTangle.Aperture

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
  (S : FaceExteriorSubstitution o cut T C obj) {t : CutTangle cut T}

/-- The marked opening of the actual singleton aperture agrees with each
moving collar wall on the defining normal equation, normal collapse, and
every time of the Thom path. The point at the original wall is the one used
by the singleton sewing isomorphism (F 223–228, 330–338, 943–947). -/
theorem opened_singleton_collar_marking (a : CutTangle.Aperture o t) (u : CutTangle.Direction) :
    let e := (S.opened t ≫ Limits.pullback.fst _ _).app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm (CutTangle.Apertures.singleton a))
    ∃ p : CutTangle.retained (S.charts e), p.val = a.collarSphere 0 u ∧
      ∀ s : ℝ≥0, (S.sheet e).f p = t.surface.f (a.collarSphere s u) ∧
        (S.lift e).collapse p = t.lift.collapse (a.collarSphere s u) ∧
        ∀ v, (S.lift e).path (v, p) = t.lift.path (v, a.collarSphere s u) := by
  obtain ⟨identify, h⟩ := S.opened_singleton_lift a
  let p₀ : a.Piece false := ⟨a.collarSphere 0 u, by
    change a.shell (collarWall 0) u ∈ _
    rw [collarWall_zero]
    exact a.shell_middle_mem_retained u⟩
  let p := identify.symm p₀
  have hp : p.val = a.collarSphere 0 u := (h p).1.symm.trans
    (congrArg Subtype.val (identify.apply_symm_apply p₀))
  obtain ⟨hf, hc, ht⟩ := S.opened_lift t (.singleton a) p
  refine ⟨p, hp, fun s ↦ ?_⟩
  obtain ⟨hf', hc', ht'⟩ := a.collarSphere_marking 0 s u
  rw [hp] at hf hc ht
  exact ⟨hf.trans hf', hc.trans hc', fun v ↦ (ht v).trans (ht' v)⟩

end ExoticS4.FaceExteriorSubstitution
