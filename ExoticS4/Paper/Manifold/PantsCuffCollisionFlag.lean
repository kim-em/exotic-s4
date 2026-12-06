import ExoticS4.Paper.Manifold.PantsCuffSubstitution
import ExoticS4.Paper.Manifold.PantsCuffFoams
import ExoticS4.Paper.Manifold.PantsCuffAperture
import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# The collision flag before contracting the joint aperture

Resolve a double dot into two adjacent marked disks on the output strand.
They fit in one larger marked disk throughout its circuit of the cuff.
The normalized simplicial replacement of this one substitution has two
vertex terms and one edge term. The edge supplies the primitive of the
split tensor, which is nonzero at its own vertex (F 354–368, 498–505).
-/

noncomputable section

namespace ExoticS4.PantsCuffMovie.CollisionFlag

open CategoryTheory Limits AlgebraicTopology HomologicalComplex StrandSubstitution

variable (k : Type) [Field k]

/-- One dot in each of the two ordered subapertures (F 354–366). -/
def distinctDots : Occupied 2 (Fin 2) :=
  ⟨Sym.ofFn id, Sym.nodup_coe_ofFn_iff.mpr Function.injective_id⟩

/-- The split coefficient is a genuine tensor basis element (F 1206–1231). -/
theorem split_ne_zero : ModuleCat.freeMk (R := k) distinctDots ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

/-- All weight-two tensors fold to zero at the joint strand (F 1217–1226). -/
theorem joint_zero : substitute k 2 (fun _ : Fin 2 => ()) = 0 :=
  ModuleCat.free_hom_ext fun s => (substitute_basis k 2 _ s).trans
    (productState_collision k 2 _ (fun h =>
      let t : Finset Unit := ⟨(Sym.map (fun _ : Fin 2 => ()) s.val).val, h⟩
      have count : t.card = 2 := (Sym.map (fun _ : Fin 2 => ()) s.val).property
      have bound := Finset.card_le_univ t
      ((by decide : ¬ 2 ≤ 1) (by simpa only [count, Fintype.card_unit] using bound))))

variable (X : TopCat.{0})

/-- Singular chains of moving marks with the actual split or joint tensor
coefficients, in weight two (F 354–366). -/
abbrev charts (I : Type) :=
  ((singularChainComplexFunctor (ModuleCat k)).obj ((strandFactors k 2).obj I)).obj X

/-- The coefficient map on all parameter simplices for the fold (F 498–505). -/
def fold : charts k X (Fin 2) ⟶ charts k X Unit :=
  ((singularChainComplexFunctor (ModuleCat k)).map (substitute k 2 (fun _ : Fin 2 => ()))).app X

theorem fold_zero : fold k X = 0 := by simp [fold, joint_zero]; rfl

/-- The negative of the oriented flag boundary on its two vertices. With
this convention the suspended summand is minus the simplex [split → joint]
(F 215–217, 498–505). -/
def boundary : charts k X (Fin 2) ⟶ (charts k X (Fin 2) ⊞ charts k X Unit) :=
  biprod.lift (𝟙 _) (-fold k X)

/-- Total chains of this one-arrow replacement. In degree n the edge
summand is the split coefficient in singular degree n-1 (F 354–366). -/
abbrev replacement := homotopyCofiber (boundary k X)

/-- Inclusion of the split chart in the two-vertex resolution (F 354–366). -/
def splitIn : charts k X (Fin 2) ⟶ replacement k X :=
  biprod.inl ≫ homotopyCofiber.inr (boundary k X)

/-- The negative oriented merger edge contracts the split double-dot chain
on the entire parameter space, including sweeps and noncycles (F 498–505). -/
def primitive : Homotopy (splitIn k X) 0 :=
  have eq : boundary k X = biprod.inl := by simp [boundary, biprod.lift_eq, fold_zero]
  (Homotopy.ofEq (congrArg (· ≫ homotopyCofiber.inr (boundary k X)) eq.symm)).trans
    (homotopyCofiber.inrCompHomotopy _ (fun j => ⟨j + 1, rfl⟩))

open scoped unitInterval
open Annular.LiftedBandCorner

/-- Place the split tensor at the common centre of the actual moving
aperture. It still survives in the unmerged chart (F 354–368). -/
def splitState : (ModuleCat.free k).obj Unit ⟶ (strandFactors k 2).obj (Fin 2) :=
  ModuleCat.freeDesc (↾fun _ => ModuleCat.freeMk distinctDots)

theorem splitState_ne_zero : splitState k ≠ 0 := fun eq =>
  split_ne_zero k ((ModuleCat.freeDesc_apply (↾fun _ : Unit => ModuleCat.freeMk distinctDots)
    ()).symm.trans (congrArg (fun f => (f : (ModuleCat.free k).obj Unit ⟶
      (strandFactors k 2).obj (Fin 2)) (ModuleCat.freeMk ())) eq))

/-- Raw placement of the split double dot along its actual periodic
aperture, over the *entire* physical fat diagonal (F 313–324, 354–368). -/
def raw := placed (TopCat.ofHom Aperture.centre) (splitState k)

/-- The earlier stationary test still detects this particular nonzero
coefficient before the merger flag is inserted (F 354–368, 578–586). -/
theorem raw_detected : ¬ Nonempty (Homotopy (raw k) 0) := fun ⟨H⟩ =>
  have vanish : placed (TopCat.ofHom Aperture.centre)
      (0 : (ModuleCat.free k).obj Unit ⟶ (strandFactors k 2).obj (Fin 2)) = 0 := by
    simp [placed]
    exact comp_zero
  splitState_ne_zero k (coefficient_eq Dots.doubleDot (H.trans (Homotopy.ofEq vanish.symm)))

/-- The *same* nonzero raw placement is null after the actual moving
merger. This pulls the edge primitive back along the common-centre map on
the diagonal, including all of its higher singular chains (F 354–368). -/
def cuffPrimitive : Homotopy (raw k ≫ splitIn k (TopCat.of Circle)) 0 :=
  ((primitive k (TopCat.of Circle)).compLeft (raw k)).trans (Homotopy.ofEq (comp_zero))

/-- Any chain realization of this substitution sends the raw placement
to a boundary by the image of the same merger edge (F 354–368). -/
def placedPrimitive {F : ChainComplex (ModuleCat k) ℕ}
    (place : replacement k (TopCat.of Circle) ⟶ F) :
    Homotopy ((raw k ≫ splitIn k (TopCat.of Circle)) ≫ place) 0 :=
  ((cuffPrimitive k).compRight place).trans (Homotopy.ofEq zero_comp)

/-- Join the two unordered angular positions (F 447–454). -/
def pair : C(Circle × Circle, Sym Circle 2) :=
  ⟨fun p => (Sym.oneHomeomorph p.1).append (Sym.oneHomeomorph p.2),
    Sym.continuous_append.comp ((Sym.oneHomeomorph.continuous.comp continuous_fst).prodMk
      (Sym.oneHomeomorph.continuous.comp continuous_snd))⟩

/-- A single choice of centre reading the common angle on every collision
cannot extend continuously to all separated pairs. The diagonal circuit
reads twice the degree of the single moving dot (F 313–324, 447–454). -/
theorem no_global_centre (read : C(Sym Circle 2, Circle)) :
    ¬ ∀ b : Circle, read (pair (b,b)) = b := by
  intro diag
  let p := Circle.expLoop
  let readPair := read.comp pair
  let square := readPair.comp (p.toContinuousMap.prodMap p.toContinuousMap)
  let line := Path.id.prod Path.id
  let left := Path.id.prod (Path.refl (0 : I))
  let top := (Path.refl (1 : I)).prod Path.id
  let single := p.map (readPair.continuous.comp (continuous_id.prodMk (continuous_const
    (y := (1 : Circle)))))
  have start := Circle.angleChange_congr (line.map square.continuous) p (fun t => diag (p t))
  have end₁ := Circle.angleChange_congr (left.map square.continuous) single (fun t =>
    congrArg (fun b => readPair (p t,b)) p.source)
  have end₂ := Circle.angleChange_congr (top.map square.continuous) single (fun t =>
    (congrArg (fun b => readPair (b,p t)) p.target).trans (congrArg read (Sym.append_comm _ _)))
  have swept := Circle.angleChange_eq_of_homotopic
    (show (line.map square.continuous).Homotopic ((left.trans top).map square.continuous) from
      ⟨(slide line (left.trans top)).map square⟩)
  rw [start, Path.map_trans, Circle.angleChange_trans, end₁, end₂,
    Circle.angleChange_eq_degree_mul, Circle.angleChange_eq_degree_mul] at swept
  have parity : (Circle.degree p : ℝ) = ↑(Circle.degree single + Circle.degree single) := by
    push_cast
    exact mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      (swept.trans (add_mul _ _ _).symm)
  have bad : Circle.degree p = Circle.degree single + Circle.degree single := by
    exact_mod_cast parity
  rw [show Circle.degree p = 1 from Circle.degree_expLoop] at bad
  omega

end ExoticS4.PantsCuffMovie.CollisionFlag
