import ExoticS4.Lib.Gl2.Blanchet.BindingIntervalStates
import ExoticS4.Lib.Gl2.Blanchet.IntervalSewingSurface
import ExoticS4.Lib.Movie.FoamSaddleFacet
import ExoticS4.Lib.Movie.FoamSaddleReflection
import Mathlib.GroupTheory.Perm.Fin

/-!
# The merge at a vertex of the planar cut

The outermost flip in a degree-zero word joins two digons (paper X, lines
4055–4058 and 4072–4078). Sew their two cup disks to the two incoming
intervals of the blue saddle disk. The component count, Euler characteristic
and blue state are computed using interval sewing.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.PlanarHom.VertexEndSurgery

open ExoticS4.Gl2.Blanchet
open ExoticS4.Movie.FoamSaddleModel

private theorem endArc_at_one (u n : Bool) :
    arcEmbedding u n 1 = !₂[branchSign n, 0] := by
  rw [arcEmbedding_apply]
  change endArc u n (2 * 1 - 1) = _
  norm_num [endArc, arcSum_outer (by norm_num : (1 / 2 : ℝ) ≤ (1 : ℝ) ^ 2)]

private theorem endArc_at_zero (u n : Bool) :
    arcEmbedding u n 0 = !₂[0, branchSign n * endSign u] := by
  rw [arcEmbedding_apply]
  change endArc u n (2 * 0 - 1) = _
  norm_num [endArc, arcSum_outer (by norm_num : (1 / 2 : ℝ) ≤ (-1 : ℝ) ^ 2)]

/-- The chronological arcs and vertical sides in cyclic order on the
boundary of the geometric saddle (X, lines 4073–4076). The ordering starts
at the positive first coordinate on the lower face. -/
def saddleBoundaryInterval (i : Fin 8) (t : unitInterval) : DiskPlane × ℝ :=
  ![(arcEmbedding false false (unitInterval.symm t), 0),
    (!₂[0, -1], (t : ℝ)),
    (arcEmbedding true true t, 1),
    (!₂[-1, 0], 1 - (t : ℝ)),
    (arcEmbedding false true (unitInterval.symm t), 0),
    (!₂[0, 1], (t : ℝ)),
    (arcEmbedding true false t, 1),
    (!₂[1, 0], 1 - (t : ℝ))] i

/-- The successor in the interval sewing uses the endpoints of the
same geometric saddle (X, lines 4073–4076). -/
theorem saddleBoundaryInterval_end (i : Fin 8) :
    saddleBoundaryInterval i 1 = saddleBoundaryInterval (finRotate 8 i) 0 := by
  fin_cases i <;> norm_num [saddleBoundaryInterval, finRotate_apply, endArc_at_one,
    endArc_at_zero, branchSign, endSign]

private theorem endArc_mem_saddleBoundary (upper negative : Bool) (t : unitInterval) :
    (arcEmbedding upper negative t, if upper then 1 else 0) ∈ saddleBoundary := by
  have ht := (endTangle upper).arc_mem_carrier (if negative then 1 else 0) t
  rw [endTangle_carrier] at ht
  have h : arcEmbedding upper negative t ∈ endSection upper := by
    cases negative <;> exact ht
  have hs : DiskPlacement.sectionAt saddle (if upper then 1 else 0) = endSection upper := by
    cases upper
    · exact sectionAt_lower (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 4))
    · exact sectionAt_upper (by norm_num : (1 : ℝ) ∈ Set.Icc (3 / 4) 1)
  rw [← hs] at h
  exact ⟨h, by cases upper <;> simp⟩

private theorem vertical_mem_saddleBoundary (p : DiskPlane) (t : ℝ)
    (ht : t ∈ Set.Icc 0 1) (hn : ‖p‖ = 1) (hp : p 0 * p 1 = 0) :
    (p, t) ∈ saddleBoundary := by
  have h : (p, t) ∈ DiskPlacement.cylinder radialSection 0 1 :=
    ⟨⟨⟨by norm_num [hn], hn.le⟩, hp⟩, ht⟩
  rw [← saddle_inter_radialBand] at h
  exact ⟨h.1, Or.inr (Or.inr hn)⟩

/-- Each interval in the sewing is realized in the marked disk boundary
(X, lines 4073–4076). -/
theorem saddleBoundaryInterval_mem (i : Fin 8) (t : unitInterval) :
    saddleBoundaryInterval i t ∈ saddleBoundary := by
  have ht : 1 - (t : ℝ) ∈ Set.Icc 0 1 := (unitInterval.symm t).property
  fin_cases i
  · exact endArc_mem_saddleBoundary false false _
  · apply vertical_mem_saddleBoundary _ _ t.property
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [norm_sq_coordinates]
    · simp
  · exact endArc_mem_saddleBoundary true true _
  · apply vertical_mem_saddleBoundary _ _ ht
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [norm_sq_coordinates]
    · simp
  · exact endArc_mem_saddleBoundary false true _
  · apply vertical_mem_saddleBoundary _ _ t.property
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [norm_sq_coordinates]
    · simp
  · exact endArc_mem_saddleBoundary true false _
  · apply vertical_mem_saddleBoundary _ _ ht
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [norm_sq_coordinates]
    · simp

private theorem mem_endTangle_of_time {z : DiskPlane × ℝ} (hz : z ∈ saddle) (upper : Bool)
    (ht : z.2 = if upper then 1 else 0) : z.1 ∈ (endTangle upper).carrier := by
  rw [endTangle_carrier]
  have h : (z.1, (if upper then 1 else 0)) ∈ saddle := ht ▸ hz
  cases upper
  · exact (sectionAt_lower (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 4))) ▸ h
  · exact (sectionAt_upper (by norm_num : (1 : ℝ) ∈ Set.Icc (3 / 4) 1)) ▸ h

private theorem vertical_axis {z : DiskPlane × ℝ} (hz : z ∈ saddle) (hn : ‖z.1‖ = 1) :
    z.1 = !₂[0, -1] ∨ z.1 = !₂[-1, 0] ∨ z.1 = !₂[0, 1] ∨ z.1 = !₂[1, 0] := by
  have he : equation z = 0 := hz.1
  have hxy : z.1 0 * z.1 1 = 0 := by
    simpa [equation, hn, cutoff_outer (by norm_num : (1 / 2 : ℝ) ≤ 1)] using he
  have hnorm := norm_sq_coordinates z.1
  rw [hn, one_pow] at hnorm
  rcases mul_eq_zero.mp hxy with hx | hy
  · have hy' : z.1 1 ^ 2 = 1 := by rw [hx] at hnorm; linarith
    rcases sq_eq_one_iff.mp hy' with hy | hy
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hx, hy])))
    · exact Or.inl (by ext i; fin_cases i <;> simp [hx, hy])
  · have hx' : z.1 0 ^ 2 = 1 := by rw [hy] at hnorm; linarith
    rcases sq_eq_one_iff.mp hx' with hx | hx
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [hx, hy])))
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hx, hy]))

/-- The two chronological pairs and the four side intervals cover the whole
boundary of the geometric saddle used in the sewing (X, lines 4073–4076). -/
theorem saddleBoundaryInterval_range :
    Set.range (fun x : Fin 8 × unitInterval => saddleBoundaryInterval x.1 x.2) =
      saddleBoundary := by
  ext z
  constructor
  · rintro ⟨⟨i, t⟩, rfl⟩
    exact saddleBoundaryInterval_mem i t
  · rintro ⟨hz, hl | hu | hn⟩
    · obtain ⟨⟨i, t⟩ | ⟨i, _⟩, he⟩ := mem_endTangle_of_time hz false hl
      · fin_cases i
        · refine ⟨⟨0, unitInterval.symm t⟩, Prod.ext ?_ hl.symm⟩
          simpa [saddleBoundaryInterval, EmbeddedBlueTangle.parametrization, endTangle] using he
        · refine ⟨⟨4, unitInterval.symm t⟩, Prod.ext ?_ hl.symm⟩
          simpa [saddleBoundaryInterval, EmbeddedBlueTangle.parametrization, endTangle] using he
      · exact i.elim0
    · obtain ⟨⟨i, t⟩ | ⟨i, _⟩, he⟩ := mem_endTangle_of_time hz true hu
      · fin_cases i
        · exact ⟨⟨6, t⟩, Prod.ext he hu.symm⟩
        · exact ⟨⟨2, t⟩, Prod.ext he hu.symm⟩
      · exact i.elim0
    · let t : unitInterval := ⟨z.2, hz.2.2⟩
      rcases vertical_axis hz hn with h | h | h | h
      · exact ⟨⟨1, t⟩, Prod.ext h.symm rfl⟩
      · exact ⟨⟨3, unitInterval.symm t⟩, Prod.ext h.symm (sub_sub_cancel _ _)⟩
      · exact ⟨⟨5, t⟩, Prod.ext h.symm rfl⟩
      · exact ⟨⟨7, unitInterval.symm t⟩, Prod.ext h.symm (sub_sub_cancel _ _)⟩

/-- The two incoming digon fillings are separate disks. On each boundary
circle mark the one interval lying at the port (X, lines 4073–4076). -/
private def cups : FacetSurface (Empty ⊕ BoundaryCycles (1 : Equiv.Perm Bool)) where
  Component := Bool
  genus _ := 0
  boundary := Sum.elim Empty.elim (Quotient.lift id (fun _ _ h => Equiv.Perm.sameCycle_one.mp h))

/-- The sides and the two incoming and two outgoing arcs subdivide the
single boundary of the saddle disk into eight intervals (X, lines 4073–4076).
Start on one incoming arc. The other is opposite it on the boundary. -/
def saddleIntervals : Bool ↪ Fin 8 where
  toFun b := if b then 4 else 0
  inj' := by decide

/-- The two intervals sewn to the digon disks are the actual incoming
arcs at the port, with their boundary orientations (X, lines 4073–4076). -/
theorem saddleBoundaryInterval_incoming (b : Bool) (t : unitInterval) :
    saddleBoundaryInterval (saddleIntervals b) t =
      (arcEmbedding false b (unitInterval.symm t), 0) := by
  cases b <;> rfl

/-- Boundary intervals at the reflected port. Reverse the cyclic order and
each interval parameter, keeping the positive first coordinate of the new
lower face as the initial point (X, lines 4030–4039 and 4073–4076). -/
def reflectedSaddleBoundaryInterval (i : Fin 8) (t : unitInterval) : DiskPlane × ℝ :=
  DiskPlacement.reflect (saddleBoundaryInterval (6 - i) (unitInterval.symm t))

private theorem reflected_succ (i : Fin 8) :
    finRotate 8 (6 - finRotate 8 i) = 6 - i := by
  decide +revert

/-- The reflected cyclic list sews consecutive intervals at the same
physical endpoint (X, lines 4030–4039 and 4073–4076). -/
theorem reflectedSaddleBoundaryInterval_end (i : Fin 8) :
    reflectedSaddleBoundaryInterval i 1 =
      reflectedSaddleBoundaryInterval (finRotate 8 i) 0 := by
  simpa only [reflectedSaddleBoundaryInterval, unitInterval.symm_one, unitInterval.symm_zero,
    reflected_succ] using
    (congrArg DiskPlacement.reflect (saddleBoundaryInterval_end (6 - finRotate 8 i))).symm

/-- The reflected incoming arc is the original upper arc with its
parameter reversed. The branch label is preserved (X, lines 4030–4039
and 4073–4076). -/
theorem reflectedSaddleBoundaryInterval_incoming (b : Bool) (t : unitInterval) :
    reflectedSaddleBoundaryInterval (saddleIntervals b) t =
      (arcEmbedding true b (unitInterval.symm t), 0) := by
  cases b <;> norm_num [reflectedSaddleBoundaryInterval, saddleIntervals, saddleBoundaryInterval,
    DiskPlacement.reflect, DiskPlacement.changeHeight]

private theorem intervalRev_involutive : Function.Involutive
    (fun i : Fin 8 => 6 - i) := by
  exact (show ∀ i : Fin 8, 6 - (6 - i) = i by decide)

/-- The reflected intervals cover the full marked boundary of the
reflected carrier (X, lines 4030–4039 and 4073–4076). -/
theorem reflectedSaddleBoundaryInterval_range :
    Set.range (fun x : Fin 8 × unitInterval => reflectedSaddleBoundaryInterval x.1 x.2) =
      DiskPlacement.reflect '' saddleBoundary := calc
  _ = Set.range ((fun x : Fin 8 × unitInterval =>
      DiskPlacement.reflect (saddleBoundaryInterval x.1 x.2)) ∘
        Prod.map (fun i => 6 - i) unitInterval.symm) := rfl
  _ = Set.range (DiskPlacement.reflect ∘
      (fun x : Fin 8 × unitInterval => saddleBoundaryInterval x.1 x.2)) :=
    (intervalRev_involutive.surjective.prodMap unitInterval.symm_involutive.surjective).range_comp _
  _ = _ := by rw [Set.range_comp, saddleBoundaryInterval_range]

/-- The blue saddle has one disk facet with one boundary, cyclically
subdivided by its side and chronological intervals (X, lines 4073–4076). -/
private def disk : FacetSurface (Empty ⊕ BoundaryCycles (finRotate 8)) where
  Component := (saddlePrefoam.forget.surface false).Component
  genus := (saddlePrefoam.forget.surface false).genus
  boundary _ := ()

/-- Subdivide the boundary of the actual reflected disk using
`reflectedSaddleBoundaryInterval`. Its incoming arcs have indices 0
and 4 (X, lines 4030–4039 and 4073–4076). -/
private def reflectedDisk : FacetSurface (Empty ⊕ BoundaryCycles (finRotate 8)) where
  Component := (reflectedSaddlePrefoam.forget.surface false).Component
  genus := (reflectedSaddlePrefoam.forget.surface false).genus
  boundary _ := ()

private theorem reflectedDisk_eq : reflectedDisk = disk := rfl

/-- The actual interval sewing of the two digon cup facets to the
incoming arcs of the saddle (X, lines 4073–4077). -/
abbrev sewn :=
  IntervalSewing.surface (Function.Embedding.refl Bool) saddleIntervals cups disk

private def saddleComponent : sewn.Component :=
  IntervalSewing.component (Function.Embedding.refl Bool) saddleIntervals cups disk (.inr ())

private theorem component_eq_saddle (K : sewn.Component) : K = saddleComponent := by
  induction K using Quot.inductionOn with
  | h a =>
    cases a with
    | inl b =>
      exact FacetGraph.component_circle _ _ b
    | inr u =>
      cases u
      rfl

private theorem cups_eulerChar (b : cups.Component) : cups.toNilPreFoam.eulerChar b = 1 := by
  have e : {c // cups.boundary c = b} ≃ Unit := {
    toFun _ := ()
    invFun _ := ⟨.inr ⟦b⟧, rfl⟩
    left_inv := by
      rintro ⟨c | c, h⟩
      · exact c.elim
      · induction c using Quotient.inductionOn with
        | h x =>
          exact Subtype.ext (congrArg
            (fun x : Bool => (Sum.inr (⟦x⟧ : BoundaryCycles (1 : Equiv.Perm Bool)) :
              Empty ⊕ BoundaryCycles (1 : Equiv.Perm Bool))) h.symm)
    right_inv _ := rfl }
  rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.boundaryCount,
    Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

private instance saddleBoundarySubsingleton : Subsingleton (BoundaryCycles (finRotate 8)) where
  allEq a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound <|
    (isCycle_finRotate_of_le (by decide : 2 ≤ 8)).sameCycle
      (Equiv.Perm.mem_support.mp (by rw [support_finRotate]; exact Finset.mem_univ x))
      (Equiv.Perm.mem_support.mp (by rw [support_finRotate]; exact Finset.mem_univ y))

private theorem disk_eulerChar (u : disk.Component) : disk.toNilPreFoam.eulerChar u = 1 := by
  have e : {c // disk.boundary c = u} ≃ Unit := {
    toFun _ := ()
    invFun _ := ⟨.inr ⟦0⟧, Subsingleton.elim (α := PUnit) _ _⟩
    left_inv := by
      rintro ⟨c | c, _⟩
      · exact c.elim
      · exact Subtype.ext (congrArg Sum.inr (Subsingleton.elim _ _))
    right_inv _ := rfl }
  rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.boundaryCount,
    Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

private theorem sum_sewn {M : Type} [AddCommMonoid M]
    (f : cups.Component → M) (g : disk.Component → M) (K : sewn.Component) :
    IntervalSewing.sum (Function.Embedding.refl Bool) saddleIntervals cups disk f g K =
      f false + f true + g () := by
  classical
  calc
    _ = ∑ a : cups.Component ⊕ disk.Component, Sum.elim f g a := by
      unfold IntervalSewing.sum FiberSum.value
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun a =>
        (component_eq_saddle _).trans (component_eq_saddle K).symm)
        (fun a => Sum.elim f g a.val) (Sum.elim f g) fun _ => rfl
    _ = _ := by
      change (∑ a : Bool ⊕ PUnit, Sum.elim f g a) = _
      simp [Fintype.sum_sum_type, add_comm (f true) (f false)]

private theorem count_sewn (K : sewn.Component) :
    IntervalSewing.count (Function.Embedding.refl Bool) saddleIntervals cups disk K = 2 := by
  rw [IntervalSewing.count, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ =>
    (component_eq_saddle _).trans (component_eq_saddle K).symm)]
  simp [Nat.card_eq_fintype_card]

private theorem sewn_eulerChar (K : sewn.Component) : sewn.toNilPreFoam.eulerChar K = 1 := by
  rw [IntervalSewing.surface_eulerChar, count_sewn]
  change IntervalSewing.sum (Function.Embedding.refl Bool) saddleIntervals cups disk
    (fun b : cups.Component => cups.toNilPreFoam.eulerChar b)
    (fun u : disk.Component => disk.toNilPreFoam.eulerChar u) K - (2 : ℕ) = 1
  rw [sum_sewn, cups_eulerChar, cups_eulerChar, disk_eulerChar]
  norm_num

/-- Each glued facet has disk Euler characteristic and exactly one output
circle, as required by the four-interval circle in X, lines 4075–4077. -/
theorem sewn_genus_boundaryCount (K : sewn.Component) :
    sewn.genus K = 0 ∧ sewn.boundaryCount K = 1 := by
  have h := sewn_eulerChar K
  rw [FacetSurface.toNilPreFoam_eulerChar] at h
  constructor <;> omega

/-- Boundary circles after attaching the two input cups (X, lines 4075–4077). -/
abbrev OutputBoundary := (Empty ⊕ Empty) ⊕ BoundaryCycles
    (PartialSewing.next (1 : Equiv.Perm Bool) (finRotate 8)
      (Function.Embedding.refl Bool) saddleIntervals)

/-- The output circle containing the first digon interval (X, lines 4075–4077). -/
def outputCircle : OutputBoundary := .inr ⟦.inl false⟧

private theorem output_eq (b : OutputBoundary) : b = outputCircle := by
  have hc := (sewn_genus_boundaryCount saddleComponent).2
  rw [FacetSurface.boundaryCount, Nat.card_eq_one_iff_unique] at hc
  let b' : {b // sewn.boundary b = saddleComponent} := ⟨b, component_eq_saddle _⟩
  let o' : {b // sewn.boundary b = saddleComponent} := ⟨outputCircle, component_eq_saddle _⟩
  exact congrArg Subtype.val (hc.1.elim b' o')

open TauCeti.CircleAlgebra

/-- After the endpoint surgery, the dots of the two digon cups are on the
same disk facet. Its state is multiplication of the cup states, as tested
against either outgoing trace-dual vector (X, lines 3990–3996, 4075–4077). -/
theorem sewn_blueState (R : Type) [CommRing R] (dots : Bool → ℕ) (i : OutputBoundary → Fin 2) :
    sewn.blueState R
      (IntervalSewing.sum (Function.Embedding.refl Bool) saddleIntervals cups disk dots
        (fun _ => 0)) i =
      blueTrace R (RankTwo.x R ^ (dots false + dots true) * blueDual R (i outputCircle)) := by
  classical
  let : Unique sewn.Component := ⟨⟨saddleComponent⟩, component_eq_saddle⟩
  let : Unique {b // sewn.boundary b = (default : sewn.Component)} :=
    ⟨⟨⟨outputCircle, component_eq_saddle _⟩⟩, fun b => Subtype.ext (output_eq b.val)⟩
  have hcoef : blueStateCoefficient R (sewn.genus saddleComponent)
      (IntervalSewing.sum (Function.Embedding.refl Bool) saddleIntervals cups disk dots
        (fun _ => 0) saddleComponent)
      (fun b : {b // sewn.boundary b = saddleComponent} => i b.val) =
      blueTrace R (RankTwo.x R ^ (dots false + dots true) * blueDual R (i outputCircle)) := by
    rw [(sewn_genus_boundaryCount saddleComponent).1, sum_sewn, add_zero, blueStateCoefficient,
      Fintype.prod_unique, pow_zero, one_mul]
    rfl
  simpa only [FacetSurface.blueState, Fintype.prod_unique, blueStateCoefficient,
    show (default : sewn.Component) = saddleComponent from rfl] using hcoef

/-- The local vertex merge contributes the undotted output cup with
coefficient one before the end-face sign (X, lines 4075–4077). -/
theorem sewn_undotted_coefficient (R : Type) [CommRing R] (b : Fin 2) :
    sewn.blueState R (fun _ => 0) (fun _ => b) = if b = 0 then 1 else 0 := by
  have h := sewn_blueState R (fun _ => 0) (fun _ => b)
  have hz : IntervalSewing.sum (Function.Embedding.refl Bool) saddleIntervals cups disk
      (fun _ => (0 : ℕ)) (fun _ => 0) = fun _ => 0 := by
    funext K
    simp only [sum_sewn, add_zero]
  calc
    _ = _ := (congrArg (fun d => sewn.blueState R d (fun _ => b)) hz.symm).trans h
    _ = _ := by
      simpa only [Fin.val_zero, Nat.zero_add, eq_comm] using blueDisk_basis_coefficient R 0 b

set_option backward.isDefEq.respectTransparency true in
private theorem blueTrace_e_mul (R : Type) [CommRing R] (j : Fin 2) (y : Blue R) :
    blueTrace R (e j * y) = MvPolynomial.X j * blueTrace R y := by
  simp [blueTrace, RankTwo.sphereTrace_apply, e_def]

private def sewnMergeCoefficient (R : Type) [CommRing R]
    (D : FacetSurface (Empty ⊕ BoundaryCycles (finRotate 8))) (a b c : Fin 2) : R :=
  MvPolynomial.constantCoeff
    ((IntervalSewing.surface (Function.Embedding.refl Bool) saddleIntervals cups D).blueState R
      (IntervalSewing.sum (Function.Embedding.refl Bool) saddleIntervals cups D
        (fun n : Bool => (if n then b else a).val) (fun _ => 0)) (fun _ => c))

/-- The coefficient of the `c`-labelled output circle of the marked vertex merge
on the two input cup states, specialized at the two equivariant parameters
zero (X, lines 3992–3996 and 4075–4077). -/
def ordinaryMergeCoefficient (R : Type) [CommRing R] (a b c : Fin 2) : R :=
  sewnMergeCoefficient R disk a b c

/-- Sew the two digon cups to the incoming intervals of the reflected
disk and specialize both equivariant parameters to zero
(X, lines 4030–4039 and 4075–4077). -/
def reflectedMergeCoefficient (R : Type) [CommRing R] (a b c : Fin 2) : R :=
  sewnMergeCoefficient R reflectedDisk a b c

/-- The reflected port induces the ordinary blue merge in the
same dot bases (X, lines 4030–4039 and 4075–4077). -/
theorem reflectedMergeCoefficient_eq (R : Type) [CommRing R] (a b c : Fin 2) :
    reflectedMergeCoefficient R a b c = ordinaryMergeCoefficient R a b c := by
  rw [reflectedMergeCoefficient, reflectedDisk_eq, ordinaryMergeCoefficient]

/-- The ordinary vertex merge is the multiplication table of `R[X]/(X²)`
on the two incoming cup bases and the four-interval output circle
(X, lines 3992–3996 and 4075–4077). -/
theorem sewn_ordinary_coefficient (R : Type) [CommRing R] (a b c : Fin 2) :
    ordinaryMergeCoefficient R a b c = if a.val + b.val = c.val then 1 else 0 := by
  rw [ordinaryMergeCoefficient, sewnMergeCoefficient, sewn_blueState]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h : a.val + b.val < 2
  · let d : Fin 2 := ⟨a.val + b.val, h⟩
    have hcoeff := blueDisk_basis_coefficient R d c
    change MvPolynomial.constantCoeff (blueTrace R (RankTwo.x R ^ d.val * blueDual R c)) =
      if d.val = c.val then 1 else 0
    rw [hcoeff]
    by_cases hdc : d = c
    · simp [hdc]
    · simp [hdc, mt Fin.ext hdc]
  · have hpow : a.val + b.val = 2 := by omega
    have hne : a.val + b.val ≠ c.val := by omega
    rw [ite_eq_right hne, hpow, RankTwo.x_sq, sub_mul, mul_assoc, (blueTrace R).map_sub,
      blueTrace_e_mul, blueTrace_e_mul]
    rw [(MvPolynomial.constantCoeff : Coeff R →+* R).map_sub,
      (MvPolynomial.constantCoeff : Coeff R →+* R).map_mul,
      (MvPolynomial.constantCoeff : Coeff R →+* R).map_mul]
    simp only [MvPolynomial.constantCoeff_X, zero_mul, sub_zero]

section TwoPortSewing

open scoped QuadraticAlgebra

/-
Two digons run between the same two ports, so their cup boundaries each
have a marked interval at both ports. Attach the saddle at the first port
and the reflected saddle at the second. The remaining two boundary cycles
are the output circles of the common two-port closure (X, lines 4083–4098).
-/

private abbrev CupInterval := Bool × Fin 4
private abbrev SaddleInterval := Bool × Fin 8
private abbrev TwoPortInterval := CupInterval ⊕ SaddleInterval

private def cupCycle : Equiv.Perm CupInterval :=
  Equiv.prodCongr (Equiv.refl _) (finRotate 4)

private def saddleCycle : Equiv.Perm SaddleInterval :=
  Equiv.prodCongr (Equiv.refl _) (finRotate 8)

private def cupSeam : Bool × Bool ↪ CupInterval where
  toFun x := (x.2, if x.1 then 2 else 0)
  inj' := by decide +revert

private def saddleSeam : Bool × Bool ↪ SaddleInterval where
  toFun x := (x.1, saddleIntervals x.2)
  inj' := by decide +revert

private def twoPortSaddleInterval (i : SaddleInterval) (t : unitInterval) : DiskPlane × ℝ :=
  if i.1 then reflectedSaddleBoundaryInterval i.2 t else saddleBoundaryInterval i.2 t

/-- The four intervals prescribed by the simultaneous sewing are the
two marked incoming arcs at each port. The second port uses the upper
arcs with reversed parameters (X, lines 4030–4039 and 4083–4098). -/
theorem twoPortSaddleInterval_incoming (p b : Bool) (t : unitInterval) :
    twoPortSaddleInterval (saddleSeam (p, b)) t =
      (arcEmbedding p b (unitInterval.symm t), 0) := by
  cases p <;> simp [twoPortSaddleInterval, saddleSeam, saddleBoundaryInterval_incoming,
    reflectedSaddleBoundaryInterval_incoming]

private abbrev twoPortCycle : Equiv.Perm TwoPortInterval :=
  PartialSewing.next cupCycle saddleCycle cupSeam saddleSeam

private def twoPortSuccessor : TwoPortInterval → TwoPortInterval
  | .inl (b, i) =>
    if i = 0 then .inr (false, saddleIntervals b + 1)
    else if i = 2 then .inr (true, saddleIntervals b + 1)
    else .inl (b, i + 1)
  | .inr (p, i) =>
    if i = 0 then .inl (false, (if p then 2 else 0) + 1)
    else if i = 4 then .inl (true, (if p then 2 else 0) + 1)
    else .inr (p, i + 1)

private theorem exchange_of_not_mem (x : TwoPortInterval)
    (h : x ∉ Set.range (cupSeam.sumMap saddleSeam)) :
    PartialSewing.exchange cupSeam saddleSeam x = x := by
  have hx := PartialSewing.exchange_preserves cupSeam saddleSeam (fun y => y = x)
    (fun e => propext (iff_of_false (fun he => h ⟨.inl e, he⟩)
      (fun he => h ⟨.inr e, he⟩))) x
  exact hx.mpr rfl

private theorem twoPortCycle_apply (x : TwoPortInterval) :
    twoPortCycle x = twoPortSuccessor x := by
  rcases x with ⟨b, i⟩ | ⟨p, i⟩
  · by_cases h₀ : i = 0
    · subst i
      simpa [twoPortCycle, PartialSewing.next, cupSeam, saddleSeam,
        saddleCycle, finRotate_apply, twoPortSuccessor] using
        congrArg (Equiv.sumCongr cupCycle saddleCycle)
          (PartialSewing.exchange_left cupSeam saddleSeam (false, b))
    · by_cases h₂ : i = 2
      · subst i
        simpa [twoPortCycle, PartialSewing.next, cupSeam, saddleSeam,
          saddleCycle, finRotate_apply, twoPortSuccessor] using
          congrArg (Equiv.sumCongr cupCycle saddleCycle)
            (PartialSewing.exchange_left cupSeam saddleSeam (true, b))
      · have hn : Sum.inl (b, i) ∉ Set.range (cupSeam.sumMap saddleSeam) := by
          rintro ⟨⟨p, a⟩ | y, h⟩
          · cases p <;> simp [cupSeam, Ne.symm h₀, Ne.symm h₂] at h
          · cases h
        rw [twoPortCycle, PartialSewing.next, Equiv.trans_apply, exchange_of_not_mem _ hn]
        simp [twoPortSuccessor, h₀, h₂, cupCycle, finRotate_apply]
  · by_cases h₀ : i = 0
    · subst i
      simpa [twoPortCycle, PartialSewing.next, cupSeam, saddleSeam, saddleIntervals,
        cupCycle, finRotate_apply, twoPortSuccessor] using
        congrArg (Equiv.sumCongr cupCycle saddleCycle)
          (PartialSewing.exchange_right cupSeam saddleSeam (p, false))
    · by_cases h₄ : i = 4
      · subst i
        simpa [twoPortCycle, PartialSewing.next, cupSeam, saddleSeam, saddleIntervals,
          cupCycle, finRotate_apply, twoPortSuccessor] using
          congrArg (Equiv.sumCongr cupCycle saddleCycle)
            (PartialSewing.exchange_right cupSeam saddleSeam (p, true))
      · have hn : Sum.inr (p, i) ∉ Set.range (cupSeam.sumMap saddleSeam) := by
          rintro ⟨y | ⟨s, b⟩, h⟩
          · cases h
          · cases b <;> simp [saddleSeam, saddleIntervals, Ne.symm h₀, Ne.symm h₄] at h
        rw [twoPortCycle, PartialSewing.next, Equiv.trans_apply, exchange_of_not_mem _ hn]
        simp [twoPortSuccessor, h₀, h₄, saddleCycle, finRotate_apply]

private def circlesOfRepresentatives {I : Type} [Finite I] (p : Equiv.Perm I)
    (label : I → Bool) (rep : Bool → I) (hlabel : ∀ i, label (p i) = label i)
    (hrep : ∀ b, label (rep b) = b) (hreach : ∀ i, p.SameCycle i (rep (label i))) :
    BoundaryCycles p ≃ Bool where
  toFun := BoundaryCycles.lift p label hlabel
  invFun b := ⟦rep b⟧
  left_inv := Quotient.ind (fun i => Quotient.sound (hreach i).symm)
  right_inv := hrep

private def twoPortCircleLabel : TwoPortInterval → Bool
  | .inl (b, i) => if b then i == 0 || i == 3 else i == 1 || i == 2
  | .inr (p, i) => if p then 0 < i.val && i.val ≤ 4 else i == 0 || 4 < i.val

private def twoPortRepresentative (b : Bool) : TwoPortInterval :=
  .inl (false, if b then 1 else 0)

/-- The simultaneous sewing on the two ports of the same pair of digons
has two outgoing circles. They are distinguished by the two consecutive
intervals of the first digon (X, lines 4083–4098). -/
def twoPortCircles : BoundaryCycles twoPortCycle ≃ Bool :=
  circlesOfRepresentatives twoPortCycle twoPortCircleLabel twoPortRepresentative
    (by simp_rw [twoPortCycle_apply]; decide)
    (by decide)
    (fun i => by
      have reach : ∀ x, ∃ n : Fin 12,
          twoPortSuccessor^[n.val] x = twoPortRepresentative (twoPortCircleLabel x) := by decide
      obtain ⟨n, hn⟩ := reach i
      exact ⟨(n.val : ℤ), by
        simpa only [zpow_natCast, Equiv.Perm.coe_pow, funext twoPortCycle_apply] using hn⟩)

private def cupCircles : BoundaryCycles cupCycle ≃ Bool :=
  circlesOfRepresentatives cupCycle Prod.fst (fun b => (b, 0)) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have reach : ∀ x : CupInterval, ∃ n : Fin 4, (cupCycle ^ n.val) x = (x.1, 0) := by decide
      obtain ⟨n, hn⟩ := reach i
      exact ⟨(n.val : ℤ), by simpa only [zpow_natCast] using hn⟩)

private def saddleCircles : BoundaryCycles saddleCycle ≃ Bool :=
  circlesOfRepresentatives saddleCycle Prod.fst (fun b => (b, 0)) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have reach : ∀ x : SaddleInterval, ∃ n : Fin 8, (saddleCycle ^ n.val) x = (x.1, 0) := by
        decide
      obtain ⟨n, hn⟩ := reach i
      exact ⟨(n.val : ℤ), by simpa only [zpow_natCast] using hn⟩)

private def indexedDisks {B : Type} [Fintype B] (e : B ≃ Bool) : FacetSurface B where
  Component := Bool
  genus _ := 0
  boundary := e

private theorem indexedDisks_eulerChar {B : Type} [Fintype B] (e : B ≃ Bool)
    (b : (indexedDisks e).Component) : (indexedDisks e).toNilPreFoam.eulerChar b = 1 := by
  let e' : {z // (indexedDisks e).boundary z = b} ≃ Unit :=
    { toFun _ := ()
      invFun _ := ⟨e.symm b, e.apply_symm_apply b⟩
      left_inv z := Subtype.ext ((congrArg e.symm z.property).symm.trans (e.symm_apply_apply _))
      right_inv _ := rfl }
  rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.boundaryCount, Nat.card_congr e']
  simp [indexedDisks]

private def fourIntervalCups : FacetSurface (Empty ⊕ BoundaryCycles cupCycle) :=
  indexedDisks ((Equiv.emptySum _ _).trans cupCircles)

private def twoSaddleDisks : FacetSurface (Empty ⊕ BoundaryCycles saddleCycle) :=
  indexedDisks ((Equiv.emptySum _ _).trans saddleCircles)

/-- Simultaneous sewing at the two distinct ports to two digon cup
disks, using the ordinary and the reflected saddle markings
(X, lines 4083–4098). -/
abbrev twoPortSewn :=
  IntervalSewing.surface cupSeam saddleSeam fourIntervalCups twoSaddleDisks

private def twoPortComponent : twoPortSewn.Component :=
  IntervalSewing.component cupSeam saddleSeam fourIntervalCups twoSaddleDisks (.inl false)

private theorem eq_twoPortComponent (K : twoPortSewn.Component) : K = twoPortComponent := by
  induction K using Quot.inductionOn with
  | h x =>
    have h (p b : Bool) :=
      FacetGraph.component_circle
        (IntervalSewing.attachment fourIntervalCups ∘ cupSeam)
        (IntervalSewing.attachment twoSaddleDisks ∘ saddleSeam) (p, b)
    cases x with
    | inl b => exact (h false b).trans (h false false).symm
    | inr p => exact (h p false).symm

private theorem sum_twoPortSewn {M : Type} [AddCommMonoid M]
    (f : Bool → M) (g : Bool → M) (K : twoPortSewn.Component) :
    IntervalSewing.sum cupSeam saddleSeam fourIntervalCups twoSaddleDisks f g K =
      (f false + f true) + (g false + g true) := by
  classical
  calc
    _ = ∑ a : Bool ⊕ Bool, Sum.elim f g a := by
      unfold IntervalSewing.sum FiberSum.value
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun a =>
        (eq_twoPortComponent _).trans (eq_twoPortComponent K).symm)
        (fun a => Sum.elim f g a.val) (Sum.elim f g) fun _ => rfl
    _ = _ := by simp [Fintype.sum_sum_type, add_comm]

private theorem twoPortSewn_eulerChar (K : twoPortSewn.Component) :
    twoPortSewn.toNilPreFoam.eulerChar K = 0 := by
  have hcount : IntervalSewing.count cupSeam saddleSeam fourIntervalCups twoSaddleDisks K = 4 := by
    rw [IntervalSewing.count, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ =>
      (eq_twoPortComponent _).trans (eq_twoPortComponent K).symm)]
    simp [Nat.card_eq_fintype_card]
  rw [IntervalSewing.surface_eulerChar, hcount, sum_twoPortSewn]
  have hcup (b : Bool) : fourIntervalCups.toNilPreFoam.eulerChar b = 1 :=
    indexedDisks_eulerChar _ b
  have hsaddle (b : Bool) : twoSaddleDisks.toNilPreFoam.eulerChar b = 1 :=
    indexedDisks_eulerChar _ b
  rw [hcup, hcup, hsaddle, hsaddle]
  rfl

/-- The two outgoing circle labels in the sewn surface, including the
empty external boundary from each of the two input families
(X, lines 4083–4098). -/
def twoPortOutputCircles : ((Empty ⊕ Empty) ⊕ BoundaryCycles twoPortCycle) ≃ Bool :=
  (Equiv.emptySum _ _).trans twoPortCircles

private def twoPortOutputAt (K : twoPortSewn.Component) :
    {b // twoPortSewn.boundary b = K} ≃ Bool :=
  (Equiv.subtypeUnivEquiv fun _ =>
    (eq_twoPortComponent _).trans (eq_twoPortComponent K).symm).trans twoPortOutputCircles

/-- With the same two input digons at both incident ports, the two
saddle disks and two cup disks sew to a single genus-zero facet with
two outgoing circles (X, lines 4083–4098). -/
theorem twoPortSewn_genus_boundaryCount (K : twoPortSewn.Component) :
    twoPortSewn.genus K = 0 ∧ twoPortSewn.boundaryCount K = 2 := by
  have hb : twoPortSewn.boundaryCount K = 2 := by
    rw [FacetSurface.boundaryCount, Nat.card_congr (twoPortOutputAt K)]
    simp [Nat.card_eq_fintype_card]
  have he := twoPortSewn_eulerChar K
  rw [FacetSurface.toNilPreFoam_eulerChar, hb] at he
  exact ⟨by omega, hb⟩

/-- The blue state of the two-port sewing, indexed by the two output
circle labels (X, lines 4083–4098). -/
def twoPortState (R : Type) [CommRing R] (dots : Bool → ℕ) (i : Bool → Fin 2) : Coeff R :=
    twoPortSewn.blueState R
      (IntervalSewing.sum cupSeam saddleSeam fourIntervalCups twoSaddleDisks dots (fun _ => 0))
      (i ∘ twoPortOutputCircles)

/-- The two port actions on the same pair of digons give the connected
two-output Frobenius state. Both input dot counts occur on the one
sewn facet (X, lines 4083–4098). -/
theorem twoPortSewn_blueState (R : Type) [CommRing R] (dots : Bool → ℕ)
    (i : Bool → Fin 2) :
    twoPortState R dots i =
    blueTrace R (RankTwo.x R ^ (dots false + dots true) *
      (blueDual R (i false) * blueDual R (i true))) := by
  classical
  have hprod (K : twoPortSewn.Component) :
      (∏ b : {b // twoPortSewn.boundary b = K}, blueDual R (i (twoPortOutputCircles b.val))) =
        blueDual R (i false) * blueDual R (i true) := calc
    _ = ∏ b : Bool, blueDual R (i b) :=
      Fintype.prod_equiv (twoPortOutputAt K) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.prod_bool]
      exact mul_comm (blueDual R (i true)) (blueDual R (i false))
  let : Unique twoPortSewn.Component := ⟨⟨twoPortComponent⟩, eq_twoPortComponent⟩
  rw [twoPortState, FacetSurface.blueState, Fintype.prod_unique, blueStateCoefficient,
    (twoPortSewn_genus_boundaryCount _).1, sum_twoPortSewn, pow_zero, one_mul, Nat.add_zero]
  exact congrArg (fun z => blueTrace R (RankTwo.x R ^ (dots false + dots true) * z)) (hprod _)

/-- The ordinary coefficient of a pair of output dot labels after the
simultaneous sewing of the two undotted digons (X, lines 4083–4098). -/
def twoPortUndottedCoefficient (R : Type) [CommRing R] (a b : Fin 2) : R :=
  MvPolynomial.constantCoeff (twoPortState R (fun _ => 0) (fun port => if port then b else a))

set_option backward.isDefEq.respectTransparency true in
/-- The two-port sewing of the undotted digons gives
`1 ⊗ X + X ⊗ 1` in ordinary circle coordinates (X, lines 4083–4098). -/
theorem twoPortUndottedCoefficient_eq (R : Type) [CommRing R] (a b : Fin 2) :
    twoPortUndottedCoefficient R a b = if a = b then 0 else 1 := calc
  _ = MvPolynomial.constantCoeff (blueTrace R (blueDual R a * blueDual R b)) := by
    simpa only [twoPortUndottedCoefficient, Bool.false_eq_true, ↓reduceIte, add_zero,
      pow_zero, one_mul] using
      congrArg (MvPolynomial.constantCoeff : Coeff R →+* R)
        (twoPortSewn_blueState R (fun _ => 0) (fun port => if port then b else a))
  _ = _ := by
    fin_cases a <;> fin_cases b <;>
      simp [blueTrace, RankTwo.sphereTrace_apply, e_def, QuadraticAlgebra.im_mul,
        blueDual_zero, blueDual_one]

end TwoPortSewing

end ExoticS4.PlanarHom.VertexEndSurgery
