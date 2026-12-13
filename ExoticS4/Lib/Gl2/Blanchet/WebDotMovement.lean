module

public import ExoticS4.Lib.Gl2.Blanchet.WebTubeDetachment
public import ExoticS4.Lib.Gl2.Blanchet.WebLocalRelationInsertion

/-!
# Dot movement across a circular red membrane

Two blue annuli meet a red disk along one ordered binding circle.
Move a dot between the annuli with the equivariant correction in
BHPW (2.8), l.500–502. This is an actual circular-binding instance;
the embedded relation at an interval binding remains separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.DotMovement

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

/-- The two external blue circles of a red membrane
(BHPW (2.8), l.500–502, and Example 4.4, l.1172–1192). -/
abbrev web := BicoloredWeb.circles (Fin 2) Empty

/-- One actual ordered circular binding (BHPW l.478–487, 730–747). -/
def boundary : WebCutBoundary web where
  intervals := FacetCorners.circlesIntervals (Fin 2) Empty
  BindingCircle := Unit
  corners := FacetCorners.circles (Fin 2) Empty

local instance : IsEmpty web.Vertex := inferInstanceAs (IsEmpty Empty)
local instance (red : Bool) : IsEmpty (boundary.corners red).Circle :=
  inferInstanceAs (IsEmpty ((FacetCorners.circles (Fin 2) Empty red).Circle))

/-- Separate binding sides from the two external blue circles
(BHPW l.478–487, 730–747). -/
def blueBoundaryEquiv : (boundary.corners false).Boundary Unit ≃ Fin 2 ⊕ Fin 2 where
  toFun := Sum.elim (fun b => .inl b.2)
    (Sum.elim (fun c => match c with
      | ⟨.inl j, _⟩ => .inr j
      | ⟨.inr e, _⟩ => e.elim) isEmptyElim)
  invFun := Sum.elim (fun j => .inl ((), j)) (fun j => .inr (.inl ⟨.inl j, rfl⟩))
  left_inv := by
    rintro (⟨⟨⟩, j⟩ | (⟨(j | e), h⟩ | c)) <;>
      first | exact e.elim | exact isEmptyElim c | rfl
  right_inv := by rintro (j | j) <;> rfl

/-- The red disk has just its one actual binding boundary
(BHPW l.710–714, 730–747). -/
def redBoundaryEquiv : (boundary.corners true).Boundary Unit ≃ Unit where
  toFun _ := ()
  invFun _ := .inl ((), ())
  left_inv := by
    rintro (⟨⟨⟩, ⟨⟩⟩ | (⟨(j | e), h⟩ | c)) <;>
      first | exact e.elim | exact isEmptyElim c | rfl | cases h
  right_inv := by rintro ⟨⟩; rfl

/-- Each blue annulus joins the binding side with the same external
label, retaining its positive or negative position (BHPW l.478–487). -/
def blueFacets : FacetSurface (Fin 2 ⊕ Fin 2) where
  Component := Fin 2
  genus _ := 0
  boundary := Sum.elim id id

/-- The actual red-membrane prefoam, with prescribed dots on its two
blue annuli and an undotted red disk (BHPW l.500–502, 1172–1192). -/
def foam (d : Fin 2 → ℕ) : WebPrefoam web where
  intervals := boundary.intervals
  BindingCircle := Unit
  corners := boundary.corners
  surface red := match red with
    | false => blueFacets.reindexBoundary blueBoundaryEquiv
    | true => FacetSurface.connected _ 0
  dots := d

variable (R : Type*) [CommRing R]

/-- The actual independent boundary state, on the common fixed
external boundary (BHPW l.730–747). -/
def state (d : Fin 2 → ℕ) : boundary.external.State R :=
  WebPrefoam.boundaryState R (foam d)

/-- Reconstructing both arguments of an ordered binding from their
trace-dual coordinates gives the original contraction
(BHPW (2.23), l.730–747). -/
theorem seam_traceDual (a b : Blue R) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      blueTrace R (a * blueDual R i) * blueTrace R (b * blueDual R j) *
        seam R (RankTwo.basis R i) (RankTwo.basis R j) 1) = seam R a b 1 := by
  simp [Fin.sum_univ_two, blueTrace, RankTwo.sphereTrace_apply,
    blueDual_zero, blueDual_one, RankTwo.basis_zero, RankTwo.basis_one,
    seam_coordinates, e_def, QuadraticAlgebra.im_mul]
  ring

/-- The equivariant dot-moving identity with arbitrary additional
blue decorations on both sides (BHPW (2.8), l.500–502). -/
theorem seam_dot_add (a b : Blue R) :
    seam R (RankTwo.x R * a) b 1 + seam R a (RankTwo.x R * b) 1 =
      (MvPolynomial.X 0 : Coeff R) * seam R a b 1 := by
  simp [seam_coordinates, QuadraticAlgebra.im_mul]
  ring

/-- The red disk contributes one before the binding is contracted
(BHPW l.710–714, 730–747). -/
theorem foam_redState (d : Fin 2 → ℕ) : ((foam d).surface true).redState R = 1 := by
  simp only [foam, FacetSurface.redState, FacetSurface.connected, Fintype.prod_unique,
    redStateCoefficient, FacetSurface.boundaryCount]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
    Nat.card_congr redBoundaryEquiv]
  norm_num

/-- The two actual blue annuli have the independent trace coefficients
of their two boundary circles, with every dot retained
(BHPW l.500–502, 710–714, 730–747). -/
theorem blueFacets_state (d : Fin 2 → ℕ) (i : (Fin 2 ⊕ Fin 2) → Fin 2) :
    blueFacets.blueState R d i =
      blueTrace R (RankTwo.x R ^ d 0 * blueDual R (i (.inl 0)) * blueDual R (i (.inr 0))) *
        blueTrace R (RankTwo.x R ^ d 1 * blueDual R (i (.inl 1)) * blueDual R (i (.inr 1))) := by
  classical
  dsimp only [FacetSurface.blueState, blueStateCoefficient, blueFacets]
  simp only [pow_zero, one_mul]
  simp only [Fin.prod_univ_two]
  rw [TubeDetachment.facetBoundary_prod
    (fun b : Fin 2 ⊕ Fin 2 => Sum.elim id id b = 0) (fun b => blueDual R (i b))]
  rw [TubeDetachment.facetBoundary_prod
    (fun b : Fin 2 ⊕ Fin 2 => Sum.elim id id b = 1) (fun b => blueDual R (i b))]
  simp [Fintype.prod_sum_type, Fin.prod_univ_two, mul_assoc]

/-- Four actual blue boundary coordinates: the two ordered binding
sides followed by the two external circles (BHPW l.730–747). -/
def fourIndexEquiv : ((Fin 2 ⊕ Fin 2) → Fin 2) ≃
    (Fin 2 × Fin 2) × (Fin 2 × Fin 2) where
  toFun i := ((i (.inl 0), i (.inl 1)), (i (.inr 0), i (.inr 1)))
  invFun k := Sum.elim ![k.1.1, k.1.2] ![k.2.1, k.2.2]
  left_inv := by intro i; funext x; rcases x with j | j <;> fin_cases j <;> rfl
  right_inv := by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

/-- The retained external basis assignment on the original boundary
(BHPW l.730–747). -/
def externalAssignment (k : Fin 2 × Fin 2) : boundary.external.BlueIndex :=
  Sum.elim (fun b => b.1.elim) (Sum.elim (fun c => match c with
    | ⟨.inl j, _⟩ => ![k.1, k.2] j
    | ⟨.inr e, _⟩ => e.elim) isEmptyElim)

/-- Cut-state coefficients of the actual annuli and red disk, before
contracting their binding (BHPW l.500–502, 730–747). -/
theorem cutState_foam (d : Fin 2 → ℕ) (i : boundary.BlueIndex) :
    WebPrefoam.cutState R (foam d) i =
      blueTrace R (RankTwo.x R ^ d 0 *
        blueDual R (i (.inl ((), (0 : Fin 2)))) * blueDual R (i (.inr (.inl ⟨.inl 0, rfl⟩)))) *
      blueTrace R (RankTwo.x R ^ d 1 *
        blueDual R (i (.inl ((), (1 : Fin 2)))) * blueDual R (i (.inr (.inl ⟨.inl 1, rfl⟩)))) := by
  rw [WebPrefoam.cutState_apply, foam_redState, one_mul]
  change (blueFacets.reindexBoundary blueBoundaryEquiv).blueState R d i = _
  rw [FacetSurface.blueState_reindexBoundary, blueFacets_state]
  rfl

/-- The full finite contraction of the membrane's actual cut state,
including its ordered circular binding (BHPW l.500–502, 730–747). -/
theorem boundaryState_foam_sum (d : Fin 2 → ℕ) :
    state R d =
      ∑ u : Fin 2 × Fin 2, ∑ v : Fin 2 × Fin 2,
        Finsupp.single (externalAssignment v)
          (blueTrace R (RankTwo.x R ^ d 0 * blueDual R u.1 * blueDual R v.1) *
            blueTrace R (RankTwo.x R ^ d 1 * blueDual R u.2 * blueDual R v.2) *
            seam R (RankTwo.basis R u.1) (RankTwo.basis R u.2) 1) := by
  classical
  rw [state, WebPrefoam.boundaryState, ← Finsupp.univ_sum_single (WebPrefoam.cutState R (foam d)),
    map_sum]
  change (∑ i : boundary.BlueIndex, boundary.contractCircularBindings R
    (Finsupp.single i (WebPrefoam.cutState R (foam d) i))) = _
  refine (Fintype.sum_equiv (ι := boundary.BlueIndex)
    (κ := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (M := boundary.external.State R)
    ((blueBoundaryEquiv.arrowCongr (Equiv.refl (Fin 2))).trans fourIndexEquiv) _
    (fun k => Finsupp.single (externalAssignment k.2)
      (blueTrace R (RankTwo.x R ^ d 0 * blueDual R k.1.1 * blueDual R k.2.1) *
        blueTrace R (RankTwo.x R ^ d 1 * blueDual R k.1.2 * blueDual R k.2.2) *
        seam R (RankTwo.basis R k.1.1) (RankTwo.basis R k.1.2) 1)) ?_).trans
          (Fintype.sum_prod_type _)
  intro i
  rw [WebCutBoundary.contractCircularBindings_single, cutState_foam]
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, fourIndexEquiv,
    blueBoundaryEquiv, WebCutBoundary.bindingWeight, boundary, Fintype.prod_unique,
    Equiv.coe_fn_mk, Equiv.symm_mk]
  congr 1
  funext b
  rcases b with ⟨b, j⟩ | (⟨(j | e), h⟩ | c)
  all_goals first | exact b.elim | exact e.elim | exact isEmptyElim c | (fin_cases j <;> rfl)

/-- The two annular boundary factors may be retained while the
ordered binding is contracted (BHPW l.730–747). -/
theorem seam_annuli (a b c d : Blue R) :
    (∑ u : Fin 2 × Fin 2,
      blueTrace R (a * blueDual R u.1 * c) * blueTrace R (b * blueDual R u.2 * d) *
        seam R (RankTwo.basis R u.1) (RankTwo.basis R u.2) 1) =
      seam R (a * c) (b * d) 1 := by
  refine (Fintype.sum_prod_type _).trans (Eq.trans ?_ (seam_traceDual R (a * c) (b * d)))
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact congrArg₂ (fun u v => u * v * seam R (RankTwo.basis R i) (RankTwo.basis R j) 1)
    (congrArg (blueTrace R) (mul_right_comm a (blueDual R i) c))
    (congrArg (blueTrace R) (mul_right_comm b (blueDual R j) d))

/-- A finite sum of coefficients on one prefoam is their sum on that
same prefoam (BHPW l.728–747). -/
theorem single_sum_pair {A : Type} (x : A) (f : Fin 2 × Fin 2 → Coeff R) :
    (∑ u, Finsupp.single x (f u)) = Finsupp.single x (∑ u, f u) := by
  exact (map_sum (Finsupp.singleAddHom x) f Finset.univ).symm

/-- Contracting the actual circular binding gives the ordered seam
of the two independently decorated annuli (BHPW l.500–502, 730–747). -/
theorem boundaryState_foam (d : Fin 2 → ℕ) :
    state R d =
      ∑ v : Fin 2 × Fin 2, Finsupp.single (externalAssignment v)
        (seam R (RankTwo.x R ^ d 0 * blueDual R v.1)
          (RankTwo.x R ^ d 1 * blueDual R v.2) 1) := by
  rw [boundaryState_foam_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  exact (single_sum_pair R (externalAssignment v) _).trans
    (congrArg (Finsupp.single (externalAssignment v))
      (seam_annuli R (RankTwo.x R ^ d 0) (RankTwo.x R ^ d 1)
        (blueDual R v.1) (blueDual R v.2)))

/-- Dot movement for the independently computed membrane boundary
state, with arbitrary additional dots on both annuli
(BHPW (2.8), l.500–502, (2.23), l.730–747). -/
theorem boundaryState_move (a b : ℕ) :
    state R ![a + 1, b] +
      state R ![a, b + 1] =
        (MvPolynomial.X 0 : Coeff R) • state R ![a, b] := by
  rw [boundaryState_foam, boundaryState_foam, boundaryState_foam]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← Finsupp.single_add, Finsupp.smul_single]
  apply congrArg (Finsupp.single (externalAssignment v))
  change seam R (RankTwo.x R ^ (a + 1) * blueDual R v.1)
      (RankTwo.x R ^ b * blueDual R v.2) 1 +
    seam R (RankTwo.x R ^ a * blueDual R v.1)
      (RankTwo.x R ^ (b + 1) * blueDual R v.2) 1 =
        (MvPolynomial.X 0 : Coeff R) *
          seam R (RankTwo.x R ^ a * blueDual R v.1) (RankTwo.x R ^ b * blueDual R v.2) 1
  simpa only [pow_succ', mul_assoc] using
    seam_dot_add R (RankTwo.x R ^ a * blueDual R v.1) (RankTwo.x R ^ b * blueDual R v.2)

/-- All membrane decorations have the same original ordered boundary
(BHPW l.478–487, 500–502). -/
def compatibleFoam (d : Fin 2 → ℕ) : (foam (fun _ => 0)).CompatiblePrefoam :=
  ⟨foam d, fun v => isEmptyElim v⟩

/-- The literal dot-moving combination on the membrane prefoams
(BHPW (2.8), l.500–502). -/
def relation (a b : ℕ) : (foam (fun _ => 0)).WebCombinations R :=
  Finsupp.single (compatibleFoam ![a + 1, b]) 1 +
    Finsupp.single (compatibleFoam ![a, b + 1]) 1 -
      (MvPolynomial.X 0 : Coeff R) • Finsupp.single (compatibleFoam ![a, b]) 1

/-- Formal disk expansion respects the dot movement calculated on the
actual membrane cut surfaces (BHPW l.500–502, 730–747). -/
theorem boundaryDiskExpansion_move (a b : ℕ) :
    (foam (fun _ => 0)).boundaryDiskExpansion R (compatibleFoam ![a + 1, b]) +
      (foam (fun _ => 0)).boundaryDiskExpansion R (compatibleFoam ![a, b + 1]) =
        (MvPolynomial.X 0 : Coeff R) •
          (foam (fun _ => 0)).boundaryDiskExpansion R (compatibleFoam ![a, b]) := by
  change (foam (fun _ => 0)).boundaryDiskMap R (compatibleFoam ![a, b])
      (state R ![a + 1, b]) +
    (foam (fun _ => 0)).boundaryDiskMap R (compatibleFoam ![a, b]) (state R ![a, b + 1]) =
      (MvPolynomial.X 0 : Coeff R) •
        (foam (fun _ => 0)).boundaryDiskMap R (compatibleFoam ![a, b]) (state R ![a, b])
  simpa only [map_add, map_smul] using
    congrArg ((foam (fun _ => 0)).boundaryDiskMap R (compatibleFoam ![a, b]))
      (boundaryState_move R a b)

/-- The actual dot-moving difference has zero formal disk expansion
(BHPW l.500–502, 730–747). -/
theorem diskExpansion_relation (a b : ℕ) :
    (foam (fun _ => 0)).diskExpansion R (relation R a b) = 0 := by
  simp only [relation, map_sub, map_add, map_smul, WebPrefoam.diskExpansion_single, one_smul]
  exact sub_eq_zero.mpr (boundaryDiskExpansion_move R a b)

/-- Dot movement on these actual membrane prefoams vanishes in both
whole-boundary evaluation arguments, against arbitrary original tests
(BHPW l.500–502, 728–774). -/
theorem relation_mem_radicals (a b : ℕ) :
    relation R a b ∈ (foam (fun _ => 0)).webRadical R ⊓
      (foam (fun _ => 0)).webClosingRadical R :=
  ⟨(foam (fun _ => 0)).mem_webRadical_of_diskExpansion_eq_zero R _ (diskExpansion_relation R a b),
    (foam (fun _ => 0)).mem_webClosingRadical_of_diskExpansion_eq_zero R _
      (diskExpansion_relation R a b)⟩

open PartialComposition in
/-- Dot movement survives actual insertion along any closed common
web into an arbitrary exterior, in both output evaluation radicals
(BHPW l.500–502, 597–627, 728–774). -/
theorem inserted_relation_mem_radicals {W U : BicoloredWeb} (a b : ℕ)
    (G : WebPrefoam U) (ι : W.Embedding web) (κ : W.reverse.Embedding U)
    (h : Compatible (foam (fun _ => 0)) G ι κ) :
    insertLinear (foam (fun _ => 0)) G ι κ h R (relation R a b) ∈
      (webPrefoam (foam (fun _ => 0)) G ι κ h).webRadical R ⊓
        (webPrefoam (foam (fun _ => 0)) G ι κ h).webClosingRadical R :=
  insertLinear_mem_radicals (foam (fun _ => 0)) G ι κ h R _ (relation_mem_radicals R a b).1

end ExoticS4.Gl2.Blanchet.DotMovement
