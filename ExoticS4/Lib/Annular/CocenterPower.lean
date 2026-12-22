module

public import ExoticS4.Lib.Annular.MarkedCocenter

/-!
# The weight-two cocenter of the normalized matching disk

Apply outer-mark reduction to length-zero insertions in the actual positive
cyclic tensor complex. The balance relation is the differential of a single
bar word, with its two seam labels (X 4447–4464).
-/

@[expose] public noncomputable section

open CategoryTheory Equiv

namespace ExoticS4.Gl2.Annular

set_option backward.isDefEq.respectTransparency false

open Hochschild

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

local notation "D" => matchingDisk hT r
local notation "A" => complex hT r

/-- The singly graded unbarred word, linear on the entire homogeneous Hom. -/
def unbarredTwo (a : Matching m) : ((D).Hom a a).deg 0 2 →ₗ[k] (A).V where
  toFun x := tensor D (cyclic D (⟨2, x.val, x.property⟩ : Arrow D a a) (Path.nil (C := D) a))
  map_add' x y := Hochschild.tensor_coeff_add (a := a) (b := a) D
    ⟨2, x.val, x.property⟩ ⟨2, y.val, y.property⟩ rfl (Path.nil (C := D) a)
  map_smul' c x := Hochschild.tensor_coeff_smul (a := a) (b := a) D c
    ⟨2, x.val, x.property⟩ (Path.nil (C := D) a)

theorem unbarredTwo_closed (a : Matching m) (x : ((D).Hom a a).deg 0 2) :
    (A).d (unbarredTwo hT r a x) = 0 := by
  let f : Arrow D a a := ⟨2, x.val, x.property⟩
  change Hochschild.boundary D (tensor D (cyclic D f (Path.nil (C := D) a))) = 0
  rw [boundary_tensor]
  exact (congrArg (relations D).mkQ (boundary_nil f)).trans (map_zero _)

/-- Project to quantum degree two, then take the class of the unbarred word. -/
def unbarredClass (a : Matching m) : ((D).Hom a a).V →ₗ[k] (A).H :=
  let f := unbarredTwo hT r a
  let c : ((D).Hom a a).deg 0 2 →ₗ[k] (A).cocycles :=
    f.codRestrict _ (unbarredTwo_closed hT r a)
  (Submodule.mkQ _).comp (c.comp ((((D).Hom a a).proj (0, 2)).codRestrict _
    fun x => ((D).Hom a a).proj_mem (0, 2) x))

theorem unbarredClass_apply (a : Matching m) (x : ((D).Hom a a).deg 0 2) :
    unbarredClass hT r a x.val =
      (A).cls (unbarredTwo hT r a x) (unbarredTwo_closed hT r a x) := by
  let y : ((D).Hom a a).deg 0 2 :=
    ⟨((D).Hom a a).proj (0, 2) x.val, ((D).Hom a a).proj_mem (0, 2) x.val⟩
  exact (A).cls_congr _ _ (congrArg (unbarredTwo hT r a)
    (Subtype.ext (((D).Hom a a).proj_of_mem (0, 2) x.property) : y = x))

private def flipArrow (a b : Matching m) (h : Arc₀.degree
    (Matching.toArc P k r a) (Matching.toArc P k r b) ∅ = 1) : Arrow D a b where
  weight := 1
  val := Arc₀.dotted₀ hT _ _ ∅
  homogeneous := show _ ∈ Arc₀.homDeg hT _ _ 1 from Submodule.subset_span ⟨⟨∅, h⟩, rfl⟩

/-- Both orders of the actual parent flip give the same cyclic class,
with homological sign positive and a change of seam (X 4454–4457). -/
theorem unbarred_balance : RestorativeBalance hT r (unbarredClass hT r) := by
  intro a p
  let b := p.flip
  let X := Matching.toArc P k r a
  let Y := Matching.toArc P k r b
  have h : Y.perm⁻¹ * X.perm = swap (a.evenFoot p.outer) (a.evenFoot p.inner) :=
    (Matching.toArc_perm a b P k r).trans p.evenPerm_flip
  have h' : X.perm⁻¹ * Y.perm = swap (a.evenFoot p.outer) (a.evenFoot p.inner) := by
    simpa using congrArg Inv.inv h
  let f := flipArrow hT r a b (Arc₀.degree_empty_of_swap h p.evenFoot_ne)
  let g := flipArrow hT r b a (Arc₀.degree_empty_of_swap h' p.evenFoot_ne)
  let x : ((D).Hom a a).deg 0 2 := ⟨(f.comp g).val, (f.comp g).homogeneous⟩
  let y : ((D).Hom b b).deg 0 2 := ⟨(g.comp f).val, (g.comp f).homogeneous⟩
  change unbarredClass hT r a x.val = unbarredClass hT r b y.val
  rw [unbarredClass_apply, unbarredClass_apply]
  symm
  have hp : 0 < f.weight := Nat.zero_lt_one
  let bar := cyclic D g (.cons f hp (Path.nil (C := D) b))
  apply (A).cls_eq_of_sub_eq_d _ _ (tensor D bar)
  exact (boundary_tensor bar).trans ((congrArg (relations D).mkQ (boundary_one g f hp)).trans
    (map_sub _ _ _))

/-- In bidegree (0,2) every word is unbarred. This proves the upper bound for
the cohomology of the entire matching complex, including all boundaries
(X 4447–4464). -/
theorem weightTwo_le_markedImage : (A).Hdeg 0 2 ≤ markedImage hT r (unbarredClass hT r) := by
  let S := markedImage hT r (unbarredClass hT r)
  let q := Submodule.mkQ ((A).coboundaries.comap (A).cocycles.subtype)
  let cycles := (S.comap q).map (A).cocycles.subtype
  have words : (A).deg 0 2 ≤ cycles := by
    apply degree_le
    rintro ⟨a, b, g, p⟩ hw
    cases p with
    | cons f hf p =>
      simp [Word.degree, OpenWord.hdeg, Hochschild.Path.length] at hw
      omega
    | nil =>
      have hg : g.weight = 2 := by
        have hz := congrArg Prod.snd hw
        simp [Word.degree, OpenWord.weight, Path.weight] at hz
        omega
      let x : ((D).Hom a a).deg 0 2 := ⟨g.val, by simpa [hg] using g.homogeneous⟩
      have eq : g = (⟨2, x.val, x.property⟩ : Arrow D a a) := Arrow.ext hg rfl
      rw [eq]
      have mem := (le_iSup (fun a : Matching m =>
        (Arc₀.homDeg hT (Matching.toArc P k r a) _ 2).map (unbarredClass hT r a)) a)
        (Submodule.mem_map_of_mem x.property)
      rw [unbarredClass_apply] at mem
      exact ⟨_, mem, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := words hx
  exact (show y = x from Subtype.ext he) ▸ hy

/-- The outer-mark bound on the actual disk cocenter for every balanced arity
(X 4454–4464). No geometric adjunction or multiplicity bound is assumed. -/
theorem finrank_weightTwo_le : Module.finrank k ((A).Hdeg 0 2) ≤ TauCeti.halfCount (2 * m) 2 := by
  let := Fintype.ofFinite (Matching.OuterMark m)
  let v := fun x : Matching.OuterMark m => orientedClass r (unbarredClass hT r) x.val.1 x.val.2
  have : Module.Finite k (Submodule.span k (Set.range v)) :=
    Module.Finite.span_of_finite k (Set.finite_range _)
  exact (Submodule.finrank_mono ((weightTwo_le_markedImage hT r).trans
    (markedImage_le_outer hT r _ (unbarred_balance hT r)))).trans
    ((finrank_range_le_card v).trans (by
      simpa only [Nat.card_eq_fintype_card] using Matching.card_outerMark_le m))

/-- Finiteness is needed in the rational multiplicity test even when the
ambient cohomology is infinite-dimensional (X 4462–4467). -/
theorem finite_weightTwo : Module.Finite k ((A).Hdeg 0 2) := by
  let v := fun x : Matching.OuterMark m => orientedClass r (unbarredClass hT r) x.val.1 x.val.2
  have : Module.Finite k (Submodule.span k (Set.range v)) :=
    Module.Finite.span_of_finite k (Set.finite_range _)
  have h := (weightTwo_le_markedImage hT r).trans
    (markedImage_le_outer hT r _ (unbarred_balance hT r))
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

end ExoticS4.Gl2.Annular
