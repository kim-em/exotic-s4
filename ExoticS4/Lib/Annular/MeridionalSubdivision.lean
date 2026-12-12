module

public import ExoticS4.Lib.Annular.OppositeCoreCylinder
public import Mathlib.Topology.Homotopy.Basic

/-!
# Sewing an arbitrary subdivision of the meridional cylinder

Use the actual longitude of the solid torus. Any strictly ordered list of
interior marks gives product slabs with independent profiles on their boundary faces.
Only the initial and final profiles are identified in the returning collar
(F 263–266, 574–576, X 1752–1760).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open Set TauCeti
open scoped unitInterval

/-- A cut at the returning meridian and any finite number of interior
marks in longitudinal order (F 263–266, 574–576). -/
structure Subdivision (n : ℕ) where
  /-- Longitude of each marked cut face, including both ends of the returning cut (F 263–266). -/
  mark : Fin (n + 2) → I
  ordered : StrictMono mark
  first : mark 0 = 0
  last : mark (Fin.last _) = 1

variable {n : ℕ} (S : Subdivision n)

namespace Subdivision

/-- Uniform marks give an explicit subdivision with any prescribed number
of interior cuts, including zero (F 263–266). -/
def uniform (n : ℕ) : Subdivision n where
  mark i := ⟨(i.val : ℝ) / (n + 1), div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
  ordered _ _ h := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mpr
    (Nat.cast_lt.mpr h)
  first := Subtype.ext (by change ((0 : ℕ) : ℝ) / ((n : ℝ) + 1) = 0; simp)
  last := Subtype.ext (by
    change ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1
    rw [Nat.cast_add_one, div_self (by positivity)])

/-- The closed longitudinal interval between two successive meridians. -/
abbrev interval (i : Fin (n + 1)) := Icc (S.mark i.castSucc) (S.mark i.succ)

/-- Each longitude belongs to a closed slab, including at the returning
meridian (F 574–576). -/
theorem cover (t : I) : ∃ i, t ∈ S.interval i := by
  by_contra! h
  have step (i : Fin (n + 1)) (hi : S.mark i.castSucc ≤ t) : S.mark i.succ < t :=
    lt_of_not_ge fun ht => h i ⟨hi, ht⟩
  have lower : ∀ j : Fin (n + 2), S.mark j ≤ t := Fin.induction
    (S.first ▸ bot_le) (fun i hi => (step i hi).le)
  exact (step (Fin.last _) (lower _)).not_ge (S.last ▸ le_top)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A whole transverse profile is carried into the solid torus at its actual
longitude (X 1748–1756). -/
def chart (i : Fin (n + 1)) : C(S.interval i × X, Circle × X) :=
  close.comp ⟨fun p => (p.1.val, p.2), (continuous_subtypeVal.comp continuous_fst).prodMk
    continuous_snd⟩

/-- The coordinate change at any transverse placement is pointwise, at
every bar length (X 1742–1756). -/
theorem chart_place (i : Fin (n + 1)) (p : S.interval i × X) (f : X → Y) :
    S.chart i (p.1, f p.2) = Prod.map id f (S.chart i p) := rfl

/-- Sew all the slabs at once by the physical longitude quotient. -/
def projection : C((Σ i : Fin (n + 1), S.interval i × X), Circle × X) :=
  ⟨fun p => S.chart p.1 p.2, continuous_sigma fun i => (S.chart i).continuous⟩

theorem projection_surjective : Function.Surjective (S.projection (X := X)) := by
  rintro ⟨z, x⟩
  obtain ⟨t, hz⟩ := unitToCircle_surjective z
  obtain ⟨i, hi⟩ := S.cover t
  exact ⟨⟨i, ⟨t, hi⟩, x⟩, Prod.ext hz rfl⟩

private theorem overlap {i j : Fin (n + 1)} (hij : i < j) {s : S.interval i}
    {t : S.interval j} (h : s.val = t.val) :
    s.val = S.mark i.succ ∧ i.succ = j.castSucc ∧ t.val = S.mark j.castSucc := by
  have hle := S.ordered.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij)
  have he := le_antisymm hle (t.property.1.trans (h ▸ s.property.2))
  exact ⟨le_antisymm s.property.2 (he ▸ h ▸ t.property.1), S.ordered.injective he,
    le_antisymm ((h ▸ s.property.2).trans_eq he) t.property.1⟩

/-- Independent data on the two boundary faces of every slab assemble to a unique global
field when the common boundary profiles agree, including at the returning
meridian. The result is for continuous fields on the actual solid torus
(F 263–266, 574–576). -/
theorem existsUnique_sew [CompactSpace X] [T2Space X]
    (f : ∀ i, C(S.interval i × X, Y)) (bankValue : Fin (n + 2) → X → Y)
    (left : ∀ i (t : S.interval i) x, t.val = S.mark i.castSucc →
      f i (t, x) = bankValue i.castSucc x)
    (right : ∀ i (t : S.interval i) x, t.val = S.mark i.succ →
      f i (t, x) = bankValue i.succ x)
    (returns : bankValue 0 = bankValue (Fin.last _)) :
    ∃! g : C(Circle × X, Y), ∀ i, g.comp (S.chart i) = f i := by
  let q := S.projection (X := X)
  let read : C((Σ i : Fin (n + 1), S.interval i × X), Y) :=
    ⟨fun p => f p.1 p.2, continuous_sigma fun i => (f i).continuous⟩
  have adj {i j : Fin (n + 1)} (hij : i < j) (s : S.interval i) (t : S.interval j) (x : X)
      (h : s.val = t.val) : f i (s, x) = f j (t, x) :=
    let ⟨hs, he, ht⟩ := S.overlap hij h
    (right i s x hs).trans ((congrArg (fun a => bankValue a x) he).trans (left j t x ht).symm)
  have seam {i j : Fin (n + 1)} (s : S.interval i) (t : S.interval j) (x : X)
      (hs : s.val = 0) (ht : t.val = 1) : f i (s, x) = f j (t, x) := by
    have h₀ := le_antisymm (s.property.1.trans_eq hs) bot_le
    have h₁ := le_antisymm le_top (ht ▸ t.property.2)
    exact (left i s x (hs.trans h₀.symm)).trans
      ((congrArg (fun a => bankValue a x) (S.ordered.injective (h₀.trans S.first.symm))).trans
        ((congrFun returns x).trans ((congrArg (fun a => bankValue a x)
          (S.ordered.injective (h₁.trans S.last.symm))).symm.trans
            (right j t x (ht.trans h₁.symm)).symm)))
  have compat : Function.FactorsThrough read q := by
    rintro ⟨i, s, x⟩ ⟨j, t, y⟩ h
    obtain ⟨rfl, he | ⟨hs, ht⟩ | ⟨hs, ht⟩⟩ := close_eq_iff.mp h
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact adj hij s t x he
      · exact congrArg (fun u => f i (u, x)) (Subtype.ext he)
      · exact (adj hji t s x he.symm).symm
    · exact seam s t x hs ht
    · exact (seam t s x ht hs).symm
  let quotient := q.continuous.isClosedMap.isQuotientMap q.continuous S.projection_surjective
  have restrict := ContinuousMap.congr_fun (quotient.lift_comp read compat)
  exact ⟨quotient.lift read compat, fun i => ContinuousMap.ext fun p => restrict ⟨i, p⟩,
    fun g hg => ContinuousMap.ext (S.projection_surjective.forall.mpr fun ⟨i, p⟩ =>
      (ContinuousMap.congr_fun (hg i) p).trans (restrict ⟨i, p⟩).symm)⟩

omit [TopologicalSpace Y] in
/-- Agreement after restricting two independently placed fields to every
slab forces agreement on the whole torus (F 263–266, 574–576). -/
theorem ext_on_charts {f g : Circle × X → Y}
    (test : ∀ i p, f (S.chart i p) = g (S.chart i p)) : f = g :=
  funext (S.projection_surjective.forall.mpr fun ⟨i, p⟩ => test i p)

/-- A continuous field on a finer subdivision determines its restriction
after removing any of the interior cuts. The transverse coordinate is
unchanged under the physical inclusion of each fine slab (F 263–266). -/
theorem sew_refinement {m : ℕ} (T : Subdivision m) (part : Fin (m + 1) → Fin (n + 1))
    (hpart : ∀ i, T.interval i ⊆ S.interval (part i))
    {f g : C(Circle × X, Y)} (fine : ∀ i t x, f (T.chart i (t, x)) =
      g (S.chart (part i) (⟨t.val, hpart i t.property⟩, x))) : f = g :=
  ContinuousMap.ext (congrFun (T.ext_on_charts (fun i p => fine i p.1 p.2)))

variable {f₀ f₁ f₂ : C(Circle × X, Y)}

/-- Entire time-dependent fields on the slabs sew if their boundary paths
agree, including on the returning boundary face (F 263–266, X 1752–1760). -/
theorem existsUnique_sew_movies [CompactSpace X] [T2Space X]
    (F : ∀ i, (f₀.comp (S.chart i)).Homotopy (f₁.comp (S.chart i)))
    (bank : Fin (n + 2) → X → C(I, Y))
    (left : ∀ i (s : S.interval i) x t, s.val = S.mark i.castSucc →
      F i (t, s, x) = bank i.castSucc x t)
    (right : ∀ i (s : S.interval i) x t, s.val = S.mark i.succ →
      F i (t, s, x) = bank i.succ x t)
    (returns : bank 0 = bank (Fin.last _)) :
    ∃! H : f₀.Homotopy f₁, ∀ i, H.compContinuousMap (S.chart i) = F i := by
  let paths i := ((F i).toContinuousMap.comp (Homeomorph.prodComm _ _).toContinuousMap).curry
  obtain ⟨p, hp, _⟩ := S.existsUnique_sew paths bank
    (fun i s x h => ContinuousMap.ext (fun t => left i s x t h))
    (fun i s x h => ContinuousMap.ext (fun t => right i s x t h)) returns
  have read i s t : p (S.chart i s) t = F i (t, s) :=
    ContinuousMap.congr_fun (ContinuousMap.congr_fun (hp i) s) t
  let H : f₀.Homotopy f₁ :=
    { toContinuousMap := p.uncurry.comp (Homeomorph.prodComm _ _).toContinuousMap
      map_zero_left := S.projection_surjective.forall.mpr fun ⟨i, s⟩ =>
        (read i s 0).trans ((F i).map_zero_left s)
      map_one_left := S.projection_surjective.forall.mpr fun ⟨i, s⟩ =>
        (read i s 1).trans ((F i).map_one_left s) }
  refine ⟨H, fun i => ContinuousMap.Homotopy.ext fun t => read i t.2 t.1, fun H' h' => ?_⟩
  exact ContinuousMap.Homotopy.ext fun t => congrFun (S.ext_on_charts
    (f := fun p => H' (t.1, p)) (g := fun p => H (t.1, p)) (fun i p =>
      (DFunLike.congr_fun (h' i) (t.1, p)).trans (read i p t.1).symm)) t.2

/-- Physically concatenate two continuous movies in time. On every slab,
its restriction is exactly the ordered concatenation of their independent
local restrictions (F 263–266, X 1752–1760). -/
theorem stack_movies (F : f₀.Homotopy f₁) (G : f₁.Homotopy f₂)
    (i : Fin (n + 1)) :
    (F.trans G).compContinuousMap (S.chart i) =
      (F.compContinuousMap (S.chart i)).trans (G.compContinuousMap (S.chart i)) := by
  apply ContinuousMap.Homotopy.ext
  rintro ⟨t, x⟩
  change (F.trans G) (t, S.chart i x) = _
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split <;> rfl

/-- The positive stationary core has transverse equation z − p at every
longitude. Its zero set is the specified positive core (X 1748–1760). -/
def positiveNormal (p : Disk) : C(SolidTorus, E2) :=
  ⟨fun z => Movie.normalComplex.symm ((z.2 : ℂ) - p),
    Movie.normalComplex.symm.continuous.comp
      ((continuous_subtypeVal.comp continuous_snd).sub continuous_const)⟩

theorem positiveNormal_zero (p : Disk) (w : SolidTorus) :
    positiveNormal p w = 0 ↔ w ∈ range (sewArc (coreInterval p true)) := by
  rw [range_sewArc_coreInterval]
  change Movie.normalComplex.symm ((w.2 : ℂ) - p) = 0 ↔ True ∧ w.2 = p
  rw [← Movie.normalComplex.symm.map_zero, Movie.normalComplex.symm.injective.eq_iff, sub_eq_zero,
    true_and, Subtype.ext_iff]

/-- A movie with the stationary positive normal framing on the placed words'
slabs is the positive identity cylinder at every point (X 1752–1760). -/
theorem positiveNormal_unique (p : Disk) (N : I × SolidTorus → E2)
    (read : ∀ i t (s : S.interval i) z, N (t, S.chart i (s, z)) =
      Movie.normalComplex.symm ((z : ℂ) - p)) :
    N = fun w => positiveNormal p w.2 :=
  funext fun w => congrFun (S.ext_on_charts
    (f := fun z => N (w.1, z)) (g := positiveNormal p) fun i z => read i w.1 z.1 z.2) w.2

/-- The same all-length test retains both ordered normals of the oppositely
oriented two-core cylinder of F 574–576 and X 1748–1760. -/
theorem coreCylinder_unique (p q : Disk) (N : I × SolidTorus → E2)
    (read : ∀ i t (s : S.interval i) z, N (t, S.chart i (s, z)) =
      Movie.normalComplex.symm (pairEquation p q z)) : N = (coreCylinder p q).f :=
  funext fun w => congrFun (S.ext_on_charts (f := fun z => N (w.1, z))
    (g := fun z => (coreCylinder p q).f (w.1, z)) fun i z => read i w.1 z.1 z.2) w.2

end Subdivision
end ExoticS4.Annular.MeridionalCut
