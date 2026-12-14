module

public import ExoticS4.Lib.Gluing.MarkedApertureCollars
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Relative cut resolution for marked product collars

A string of standard unary collars in one physical annulus is specified by
its ordered walls. The long edge is the whole subannulus, and repeated walls
give the formal units. Shared levels avoid every wall, so each face inherits
the prescribed levels (F 326–338, 399–426, 831–854).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace TauCeti
open scoped NNReal Simplicial

namespace ExoticS4.ApertureCollar

open Annular.IntermediateStringCuts Annular.MeridionalCut CutTangle.Aperture

/-- Inward wall coordinates for strings of standard unary collars, with
strict increase on positive edges and repeated coordinates at units
(F 326–338). -/
abbrev strings : SimplicialObject TopCat.{0} where
  obj n := TopCat.of {w : Fin (n.unop.len + 1) → ℝ≥0 // Monotone w}
  map {n m} f := TopCat.ofHom ⟨fun w ↦ ⟨w.val ∘ f.unop.toOrderHom,
    w.property.comp f.unop.toOrderHom.monotone⟩, by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (continuous_apply (f.unop.toOrderHom i)).comp
        (continuous_subtypeVal : Continuous
          (Subtype.val : {w : Fin (n.unop.len + 1) → ℝ≥0 // Monotone w} → _))⟩
  map_id n := by
    ext w : 1
    rfl
  map_comp f g := by
    ext w : 1
    rfl

/-- The wall coordinates stored by a string of product collars (F 330–338). -/
def wall {n : SimplexCategoryᵒᵖ} (w : strings.obj n) :
    Fin (n.unop.len + 1) → ℝ≥0 :=
  w.val

/-- Ordered walls give nonnegative length for every edge (F 330–338). -/
theorem monotone_wall {n : SimplexCategoryᵒᵖ} (w : strings.obj n) :
    Monotone (wall w) :=
  w.property

/-- Face and degeneracy maps pull back the same physical walls (F 333–338). -/
theorem wall_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (w : strings.obj n)
    (i : Fin (m.unop.len + 1)) :
    wall (strings.map f w) i = wall w (f.unop.toOrderHom i) :=
  rfl

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {t : CutTangle cut T}

/-- Each edge of a collar string is the actual radial path with its endpoint
walls, using the original angular marking (F 326–338, 831–854). -/
def edge {n : SimplexCategoryᵒᵖ} (a : CutTangle.Aperture o t) (w : strings.obj n)
    (i j : Fin (n.unop.len + 1)) (u : CutTangle.Direction) : MoorePath cut.Face :=
  a.productCollar (wall w i) (wall w j - wall w i) u

/-- The edge runs to the prescribed inner wall (F 330–338). -/
theorem edge_target {n : SimplexCategoryᵒᵖ} (a : CutTangle.Aperture o t) (w : strings.obj n)
    {i j : Fin (n.unop.len + 1)} (h : i ≤ j) (u : CutTangle.Direction) :
    (edge a w i j u).target = a.collarSphere (wall w j) u := by
  rw [edge, productCollar_target, add_tsub_cancel_of_le (monotone_wall w h)]

/-- A repeated wall gives the length-zero collar on the indicated marking
(F 326–338). -/
theorem edge_unit {n : SimplexCategoryᵒᵖ} (a : CutTangle.Aperture o t) (w : strings.obj n)
    (i : Fin (n.unop.len + 1)) (u : CutTangle.Direction) :
    edge a w i i u = MoorePath.refl (a.collarSphere (wall w i) u) := by
  rw [edge, tsub_self, productCollar_zero]

private theorem trans_congr_right {A : Type} [TopologicalSpace A]
    {p q q' : MoorePath A} (h : q = q') {h₁ : p.target = q.source}
    {h₂ : p.target = q'.source} :
    p.trans q h₁ = p.trans q' h₂ := by
  subst q'
  rfl

/-- For a two-arrow string the middle face is concatenation, with the same
start, intermediate and end markings (F 330–338, 844–854). -/
theorem edge_trans {n : SimplexCategoryᵒᵖ} (a : CutTangle.Aperture o t) (w : strings.obj n)
    {i j k : Fin (n.unop.len + 1)} (hij : i ≤ j) (hjk : j ≤ k) (u : CutTangle.Direction) :
    (edge a w i j u).trans (edge a w j k u) (by
      rw [edge_target a w hij u, edge, productCollar_source]) = edge a w i k u := by
  have h₁ := monotone_wall w hij
  have h₂ := monotone_wall w hjk
  have hh := a.productCollar_trans (wall w i) (wall w j - wall w i) (wall w k - wall w j) u
  calc
    _ = (edge a w i j u).trans
        (a.productCollar (wall w i + (wall w j - wall w i)) (wall w k - wall w j) u)
        (by rw [edge, productCollar_target, productCollar_source]) :=
      trans_congr_right (congrArg (fun s ↦ a.productCollar s (wall w k - wall w j) u)
        (add_tsub_cancel_of_le h₁).symm)
    _ = _ := by
      simpa only [edge, add_comm (wall w j - wall w i), tsub_add_tsub_cancel h₂ h₁] using hh

/-- A prescribed face uses the same collar for each of its edges, including
long edges and repeated vertices (F 330–338, 843–854). -/
theorem edge_map {n m : SimplexCategoryᵒᵖ} (a : CutTangle.Aperture o t) (f : n ⟶ m)
    (w : strings.obj n) (i j : Fin (m.unop.len + 1)) (u : CutTangle.Direction) :
    edge a (strings.map f w) i j u =
      edge a w (f.unop.toOrderHom i) (f.unop.toOrderHom j) u := by
  rfl

/-- Radial levels cross each positive marked strand transversely. The
displayed height is the norm of its physical input-chart coordinate
(F 388–401). -/
theorem deriv_collarRadius_negative (s l : ℝ≥0) (hl : 0 < l) {r : ℝ} (hr : 0 ≤ r) :
    deriv (fun x : ℝ ↦ collarRadius (s + x * l)) r < 0 := by
  let z : ℝ := s + r * l
  have hz : 0 ≤ z := add_nonneg s.property (mul_nonneg hr l.property)
  have hd : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x)) 2 z := by
    simpa using ((hasDerivAt_id z).const_add 1).const_mul 2
  have hp : 0 < 2 * (1 + z) := by positivity
  have h : HasDerivAt collarRadius (-(2 : ℝ) / (2 * (1 + z)) ^ 2 / 3) z := by
    unfold collarRadius
    simpa only [one_div, Pi.inv_apply] using (((hd.inv hp.ne').const_add 1).div_const 3)
  have ha : HasDerivAt (fun x : ℝ ↦ s + x * l) (l : ℝ) r := by
    simpa using ((hasDerivAt_id r).mul_const (l : ℝ)).const_add (s : ℝ)
  have hcomp := HasDerivAt.comp r
    (show HasDerivAt collarRadius (-(2 : ℝ) / (2 * (1 + z)) ^ 2 / 3) (s + r * l) from h)
    ha
  change HasDerivAt (fun x : ℝ ↦ collarRadius (s + x * l)) _ r at hcomp
  rw [hcomp.deriv]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hp)) (by norm_num)) hl

/-- The fixed level misses both boundary spheres of the physical radial
collar. For a formal unit it misses the one retained sphere (F 399–426). -/
def levelOpen (l : ℝ) : Opens (strings _⦋1⦌) where
  carrier := {w | l ≠ collarRadius (wall w 0) ∧ l ≠ collarRadius (wall w 1)}
  is_open' := by
    have hc (i : Fin 2) : Continuous (fun w : strings _⦋1⦌ ↦ collarRadius (wall w i)) :=
      continuous_collarRadius_nnreal.comp ((continuous_apply i).comp
        (continuous_subtypeVal : Continuous (Subtype.val : (strings _⦋1⦌) → _)))
    exact (isOpen_ne_fun continuous_const (hc 0)).inter
      (isOpen_ne_fun continuous_const (hc 1))

/-- Relative to prescribed parameter faces, resolving strings of product
collars by ordered shared radial cuts preserves their singular chains.
The same opens test the composite and the formal unit faces (F 399–426,
831–854). -/
theorem quasiIso_relativeCollarAugmentation {Y : SimplicialObject TopCat.{0}}
    (f : Y ⟶ strings) (k : Type) [CommRing k] {J : Set ℝ}
    (hJ : IsOpen J) (hne : J.Nonempty) :
    let U := restrictLevels levelOpen J
    QuasiIso (relativeSharedAugmentation
      (U₀ := fun l ↦ Opens.comap (f.app (op ⦋1⦌)).hom (U l)) (V₀ := U)
      f (fun _ _ hx ↦ hx) k) := by
  apply quasiIso_relativeSharedAugmentation_comap
  intro n x
  obtain ⟨l, hl, hx⟩ := exists_sharedLevel strings levelOpen
    (fun w ↦ by
      change IsOpen ({collarRadius (wall w 0)}ᶜ ∩ {collarRadius (wall w 1)}ᶜ)
      exact isOpen_compl_singleton.inter isOpen_compl_singleton)
    (fun w ↦ by
      change Dense ({collarRadius (wall w 0)}ᶜ ∩ {collarRadius (wall w 1)}ᶜ)
      exact (dense_compl_singleton _).inter_of_isOpen_right
        (dense_compl_singleton _) isOpen_compl_singleton) hJ hne n x
  exact ⟨l, mem_iInter.mpr fun e ↦ by
    simpa only [restrictLevels, ite_eq_left hl] using mem_iInter.mp hx e⟩

end ExoticS4.ApertureCollar

namespace ExoticS4.FaceExteriorSubstitution

open ApertureCollar

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
  (S : FaceExteriorSubstitution o cut T C obj) {t : CutTangle cut T}

/-- Every edge of the product-collar string, including a composition face
or a unit, carries the original singleton opening's normal equation,
collapse map, and full Thom path (F 223–228, 330–338, 843–854, 943–947). -/
theorem opened_singleton_collar_string_marking {n : SimplexCategoryᵒᵖ}
    (a : CutTangle.Aperture o t) (w : strings.obj n) (u : CutTangle.Direction) :
    let e := (S.opened t ≫ Limits.pullback.fst _ _).app (op ⦋0⦌)
      (nerveEquiv.symm (CutTangle.Apertures.singleton a))
    ∃ p : CutTangle.retained (S.charts e), p.val = a.collarSphere 0 u ∧
      ∀ (i j : Fin (n.unop.len + 1)) (r : ℝ≥0),
        (S.sheet e).f p = t.surface.f (edge a w i j u r) ∧
        (S.lift e).collapse p = t.lift.collapse (edge a w i j u r) ∧
        ∀ v, (S.lift e).path (v, p) = t.lift.path (v, edge a w i j u r) := by
  obtain ⟨p, hp, h⟩ := S.opened_singleton_collar_marking a u
  exact ⟨p, hp, fun i j r ↦ h (wall w i + min r (wall w j - wall w i))⟩

end ExoticS4.FaceExteriorSubstitution
