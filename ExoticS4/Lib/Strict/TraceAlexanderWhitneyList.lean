/-
Multi-track cyclic Alexander–Whitney chain map, strict section identity,
Eilenberg–Zilber deformation retract, and `PlanarHom.trackTensor` transport for
arbitrary finite lists of strict dg bimodules.
Route S K.9; F l.254–266, 562–576; X l.4115–4130.
-/

import ExoticS4.Lib.Strict.TraceAlexanderWhitney
import ExoticS4.Lib.Strict.TraceShuffleCoherence
import ExoticS4.Lib.Strict.TraceCategoryUnit
import ExoticS4.Lib.Strict.RelativeFubini
import ExoticS4.Paper.PlanarHom.TensorModel
import ExoticS4.Paper.PlanarHom.TensorBound
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Multi-track cyclic Alexander–Whitney and Eilenberg–Zilber retracts

Extending the binary cyclic Eilenberg–Zilber deformation retract of
`TraceAlexanderWhitney.lean` (`Trace.ezDeformationRetract`) to arbitrary finite lists
`Ps : List (EndoBimodule k)` of strict dg endobimodules `(C, P)` over any commutative ring `k`:

1. **Empty product (`unitTraceRetract`)**: for the scalar unit dg endobimodule
   `unitBimodule k = Bimodule.diagonal (DGCat.scalar k)`, all positive-length reduced bar layers
   vanish identically, giving a strict chain isomorphism and hence a bigraded deformation retract
   `unitTraceRetract k : GComplex.DeformationRetract (complex (unitBimodule k)) (GComplex.unit k)`
   with zero contracting homotopy.
2. **Iterated external product (`boxtimesList`, `ezDeformationRetractList`)**: folding on the right
   by `Bimodule.boxtimes` with `unitEndoBimodule k`, we construct
   `ezDeformationRetractList Ps` from `complex (boxtimesList Ps).2` onto
   `(Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k)`
   (`= PlanarHom.trackTensor`), yielding `alexanderWhitneyList Ps`, `shuffleList Ps`, the strict
   section identity `alexanderWhitneyList_comp_shuffleList Ps`, quasi-isomorphisms
   `alexanderWhitneyList_quasiIso` and `shuffleList_quasiIso`, and length-zero insertion formulas
   `alexanderWhitneyList_insertZero` and `shuffleList_insertZero`.
3. **Compatibility and associativity**: explicit formulas on `nil`, `singleton` (comparing with
   `GComplex.DeformationRetract.unitRight` and `Trace.inrCoefficient`), `cons`, binary pairs
   `[P, Q]`, and general list concatenation `Ps ++ Qs` (`shuffleList_append` on chains and
   `alexanderWhitneyList_append_mapH` on cohomology).
4. **Field-coefficient `PlanarHom.trackTensor` transport (X l.4115–4130)**: over a field `k`,
   whenever each factor trace `complex P.2` is supported in `h ≤ 0` and `δ = h + q ≥ 0` and
   satisfies `GComplex.BrundanStroppelBound`, the multi-track external-product trace
   `complex (boxtimesList Ps).2` satisfies `CohHLE 0`, `CohGE 0`, concentration at `(0, 0)` along
   `δ = 0`, and `finrank k (Hdeg 0 0) = (Ps.map fun P => finrank k ((complex P.2).deg 0 0)).prod`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open TensorProduct DirectSum DGCat GComplex BarShuffle

/-! ### Section 1: Bundled endobimodules and the empty (unit) trace retract -/

section UnitTrace

variable (k : Type) [CommRing k]

/-- A bundled strict dg endobimodule `(C, P)` with `P : Bimodule C C`. -/
abbrev EndoBimodule := Σ C : DGCat k, Bimodule C C

/-- The scalar unit dg endobimodule `Bimodule.diagonal (DGCat.scalar k)`. -/
abbrev unitBimodule : Bimodule (DGCat.scalar k) (DGCat.scalar k) :=
  Bimodule.diagonal (DGCat.scalar k)

/-- The bundled scalar unit endobimodule. -/
abbrev unitEndoBimodule : EndoBimodule k :=
  ⟨DGCat.scalar k, unitBimodule k⟩

variable {k}

private theorem scalar_obj_eq (a b : (DGCat.scalar k).Obj) : a = b := by
  cases a
  cases b
  rfl

private theorem mem_identities_scalar (a b : (DGCat.scalar k).Obj) (r : k) :
    r ∈ identities (DGCat.scalar k) a b := by
  have hab : a = b := scalar_obj_eq a b
  subst hab
  have h1 : (DGCat.scalar k).id a ∈ identities (DGCat.scalar k) a a :=
    Submodule.subset_span ⟨rfl, rfl⟩
  have hr : r = r • (DGCat.scalar k).id a := by
    change r = r * 1
    exact (mul_one r).symm
  rw [hr]
  exact Submodule.smul_mem _ r h1

/-- Every arrow in `DGCat.scalar k` is a scalar multiple of the identity, so reduction kills it. -/
theorem reduce_scalar_eq_zero (a b : (DGCat.scalar k).Obj) (r : k) :
    reduce (DGCat.scalar k) a b r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (mem_identities_scalar a b r)

/-- Every reduced bar slot of `DGCat.scalar k` is zero. -/
theorem reduced_scalar_eq_zero (a b : (DGCat.scalar k).Obj)
    (u : Reduced (DGCat.scalar k) a b) : u = 0 := by
  obtain ⟨r, rfl⟩ := (identities (DGCat.scalar k) a b).mkQ_surjective u
  exact reduce_scalar_eq_zero a b r

/-- Every positive-length normalized bar tail over `DGCat.scalar k` vanishes. -/
theorem tail_unitBimodule_succ_eq_zero (a c : (DGCat.scalar k).Obj) (n : ℕ)
    (x : Tail (unitBimodule k) a (n + 1) c) : x = 0 := by
  classical
  refine DirectSum.induction_on x rfl (fun b z => ?_) (fun u v hu hv => by rw [hu, hv, add_zero])
  have hz : z = 0 := by
    refine TensorProduct.inductionOn z (fun u t => ?_)
      (fun u v hu hv => by rw [hu, hv, add_zero])
    rw [reduced_scalar_eq_zero b c u, TensorProduct.zero_tmul]
  rw [hz, map_zero]

/-- Every positive-length normalized cyclic layer of `unitBimodule k` vanishes. -/
theorem layer_unitBimodule_succ_eq_zero (n : ℕ) (x : Layer (unitBimodule k) (n + 1)) : x = 0 := by
  classical
  refine DirectSum.induction_on x rfl (fun a t => ?_) (fun u v hu hv => by rw [hu, hv, add_zero])
  rw [tail_unitBimodule_succ_eq_zero a a n t, map_zero]

variable (k)

open Classical in
/-- Projection from `complex (unitBimodule k)` to `GComplex.unit k` taking the `(0, ())` entry. -/
def unitTraceProjectMap : (complex (unitBimodule k)).V →ₗ[k] (GComplex.unit k).V :=
  DirectSum.component k (DGCat.scalar k).Obj
    (fun a => Tail (unitBimodule k) a 0 a) (DGCat.scalarObj k) ∘ₗ
  DirectSum.component k ℕ (Layer (unitBimodule k)) 0

/-- The unit trace projection is left-inverse to length-zero insertion. -/
theorem unitTraceProjectMap_insertZero (a : (DGCat.scalar k).Obj) (r : k) :
    unitTraceProjectMap k (insertZero (unitBimodule k) a r) = r := by
  classical
  have ha : a = DGCat.scalarObj k := scalar_obj_eq a (DGCat.scalarObj k)
  subst ha
  rw [insertZero_eq_sumIncl (unitBimodule k)]
  dsimp only [unitTraceProjectMap, LinearMap.comp_apply]
  let y : Layer (unitBimodule k) 0 :=
    DirectSum.lof k (DGCat.scalar k).Obj
      (fun b => Tail (unitBimodule k) b 0 b) (DGCat.scalarObj k) r
  have h0 : GComplex.sumIncl (layerComplex (unitBimodule k)) 0
      (GComplex.sumIncl (fun b => normalizedTail (unitBimodule k) b 0 b) (DGCat.scalarObj k) r) =
      DirectSum.lof k ℕ (Layer (unitBimodule k)) 0 y := by
    refine (lof_dec_irrel (k := k) (N := Layer (unitBimodule k))
      (fun a b => Classical.propDecidable (a = b)) instDecidableEqNat 0 _).trans ?_
    exact congrArg (DirectSum.lof k ℕ (Layer (unitBimodule k)) 0)
      (lof_dec_irrel (k := k) (N := fun b => Tail (unitBimodule k) b 0 b)
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) (DGCat.scalarObj k) r)
  have h1 : DirectSum.component k ℕ (Layer (unitBimodule k)) 0
      (DirectSum.lof k ℕ (Layer (unitBimodule k)) 0 y) = y :=
    DirectSum.of_eq_same 0 y
  have h2 : DirectSum.component k (DGCat.scalar k).Obj
      (fun b => Tail (unitBimodule k) b 0 b) (DGCat.scalarObj k) y = r :=
    DirectSum.of_eq_same (β := fun b => Tail (unitBimodule k) b 0 b)
      (DGCat.scalarObj k) (r : Tail (unitBimodule k) (DGCat.scalarObj k) 0 (DGCat.scalarObj k))
  exact (congrArg (DirectSum.component k (DGCat.scalar k).Obj
    (fun b => Tail (unitBimodule k) b 0 b) (DGCat.scalarObj k))
    ((congrArg (DirectSum.component k ℕ (Layer (unitBimodule k)) 0) h0).trans h1)).trans h2

/-- Every chain in `complex (unitBimodule k)` is the length-zero insertion of its projection. -/
theorem insertZero_unitTraceProjectMap (x : (complex (unitBimodule k)).V) :
    insertZero (unitBimodule k) (DGCat.scalarObj k) (unitTraceProjectMap k x) = x := by
  classical
  refine DirectSum.induction_on x (by rw [map_zero, map_zero]) (fun n y => ?_)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv])
  cases n with
  | zero =>
    refine DirectSum.induction_on y (by rw [map_zero, map_zero, map_zero]) (fun a r => ?_)
      (fun u v hu hv => by rw [map_add, map_add, map_add, hu, hv])
    have ha : a = DGCat.scalarObj k := scalar_obj_eq a (DGCat.scalarObj k)
    subst ha
    have hof : DirectSum.of (Layer (unitBimodule k)) 0
        (DirectSum.of (fun b => Tail (unitBimodule k) b 0 b) (DGCat.scalarObj k) r) =
        insertZero (unitBimodule k) (DGCat.scalarObj k) r := by
      rw [insertZero_eq_sumIncl (unitBimodule k)]
      refine (lof_dec_irrel (k := k) (N := Layer (unitBimodule k))
        (fun a b => Classical.propDecidable (a = b)) instDecidableEqNat 0 _).symm.trans ?_
      exact congrArg (GComplex.sumIncl (layerComplex (unitBimodule k)) 0)
        (lof_dec_irrel (k := k) (N := fun b => Tail (unitBimodule k) b 0 b)
          (fun a b => Classical.propDecidable (a = b))
          (fun a b => Classical.propDecidable (a = b)) (DGCat.scalarObj k) r).symm
    rw [hof, unitTraceProjectMap_insertZero]
  | succ m =>
    rw [layer_unitBimodule_succ_eq_zero m y, map_zero, map_zero, map_zero]

/-- Length-zero inclusion `GComplex.unit k → complex (unitBimodule k)`. -/
def unitTraceEmbed : GComplex.Hom (GComplex.unit k) (complex (unitBimodule k)) :=
  insertZeroHom (unitBimodule k) (DGCat.scalarObj k)

/-- Chain projection `complex (unitBimodule k) → GComplex.unit k`. -/
def unitTraceProject : GComplex.Hom (complex (unitBimodule k)) (GComplex.unit k) where
  f := unitTraceProjectMap k
  comm := LinearMap.ext fun x => by
    have hx : x = insertZero (unitBimodule k) (DGCat.scalarObj k) (unitTraceProjectMap k x) :=
      (insertZero_unitTraceProjectMap k x).symm
    change unitTraceProjectMap k ((complex (unitBimodule k)).d x) = (0 : k)
    conv_lhs => rw [hx]
    rw [complex_d_insertZero (unitBimodule k) (DGCat.scalarObj k)]
    change unitTraceProjectMap k (insertZero (unitBimodule k) (DGCat.scalarObj k) (0 : k)) = 0
    rw [unitTraceProjectMap_insertZero]
  deg_le h q x hx := by
    by_cases h0 : h = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h0
      exact GComplex.mem_ofModule_deg_zero (k := k) k (unitTraceProjectMap k x)
    · have hx0 : x ∈ (complex (unitBimodule k)).deg 0 0 := by
        rw [← insertZero_unitTraceProjectMap k x]
        exact insertZero_mem (unitBimodule k) (DGCat.scalarObj k)
          (GComplex.mem_ofModule_deg_zero (k := k) k (unitTraceProjectMap k x))
      have hne : ((0, 0) : ℤ × ℤ) ≠ (h, q) := fun e =>
        h0 ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
      have hxzero : x = 0 := by
        rw [← (complex (unitBimodule k)).proj_of_mem (h, q) hx,
          (complex (unitBimodule k)).proj_of_mem_ne (r := (0, 0)) hne hx0]
      change unitTraceProjectMap k x ∈ (GComplex.unit k).deg h q
      rw [hxzero, map_zero]
      exact zero_mem _

/-- Bigraded deformation retract (in fact, strict chain isomorphism with zero homotopy)
from `complex (unitBimodule k)` onto `GComplex.unit k` over any commutative ring `k`. -/
def unitTraceRetract :
    GComplex.DeformationRetract (complex (unitBimodule k)) (GComplex.unit k) where
  project := unitTraceProject k
  embed := unitTraceEmbed k
  homotopy := 0
  homotopy_deg _ := zero_mem _
  project_include r := unitTraceProjectMap_insertZero k (DGCat.scalarObj k) r
  contract x := by
    change (complex (unitBimodule k)).d 0 + 0 =
      x - (unitTraceEmbed k).f ((unitTraceProject k).f x)
    have hEq : (unitTraceEmbed k).f ((unitTraceProject k).f x) = x :=
      insertZero_unitTraceProjectMap k x
    rw [map_zero, add_zero, hEq, sub_self]

end UnitTrace

/-! ### Section 2: Iterated external product and multi-track Eilenberg–Zilber retract -/

section MultiTrack

variable {k : Type} [CommRing k]

/-- Iterated external product of a finite list of strict dg endobimodules, folding on the right
with `unitEndoBimodule k` as the empty product. -/
def boxtimesList : List (EndoBimodule k) → EndoBimodule k
  | [] => unitEndoBimodule k
  | P :: Ps => ⟨P.1.tensor (boxtimesList Ps).1, P.2.boxtimes (boxtimesList Ps).2⟩

/-- `boxtimesList` is the right fold of binary external products starting at
`unitEndoBimodule k`. -/
theorem boxtimesList_eq_foldr (Ps : List (EndoBimodule k)) :
    boxtimesList Ps =
      Ps.foldr (fun P Q => ⟨P.1.tensor Q.1, P.2.boxtimes Q.2⟩) (unitEndoBimodule k) := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    change (⟨P.1.tensor (boxtimesList Ps).1, P.2.boxtimes (boxtimesList Ps).2⟩ : EndoBimodule k) =
      ⟨P.1.tensor (Ps.foldr (fun P Q => ⟨P.1.tensor Q.1, P.2.boxtimes Q.2⟩)
        (unitEndoBimodule k)).1,
       P.2.boxtimes (Ps.foldr (fun P Q => ⟨P.1.tensor Q.1, P.2.boxtimes Q.2⟩)
        (unitEndoBimodule k)).2⟩
    rw [ih]

/-- Iterated bigraded Eilenberg–Zilber deformation retract from the cyclic trace of
`boxtimesList Ps` onto the ordered tensor product of the factor traces
(Route S K.9; F l.254–266, 562–576; X l.4115–4127). -/
def ezDeformationRetractList :
    (Ps : List (EndoBimodule k)) →
    GComplex.DeformationRetract (complex (boxtimesList Ps).2)
      ((Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k))
  | [] => unitTraceRetract k
  | P :: Ps =>
      ((GComplex.DeformationRetract.id (complex P.2)).tensor
          (ezDeformationRetractList Ps)).comp
        (ezDeformationRetract P.2 (boxtimesList Ps).2)

/-- Multi-track cyclic Alexander–Whitney chain map from `complex (boxtimesList Ps).2`
to `(Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k)`
(Route S K.9; X l.4115–4127). -/
def alexanderWhitneyList (Ps : List (EndoBimodule k)) :
    GComplex.Hom (complex (boxtimesList Ps).2)
      ((Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k)) :=
  (ezDeformationRetractList Ps).project

/-- Multi-track cyclic Eilenberg–Zilber shuffle chain map from
`(Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k)` to
`complex (boxtimesList Ps).2` (Route S K.9; F l.254–266, 562–576). -/
def shuffleList (Ps : List (EndoBimodule k)) :
    GComplex.Hom ((Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k))
      (complex (boxtimesList Ps).2) :=
  (ezDeformationRetractList Ps).embed

/-- Multi-track contracting homotopy of bidegree `(-1, 0)`. -/
def ezHomotopyList (Ps : List (EndoBimodule k)) :
    (complex (boxtimesList Ps).2).V →ₗ[k] (complex (boxtimesList Ps).2).V :=
  (ezDeformationRetractList Ps).homotopy

/-- Strict section identity `alexanderWhitneyList Ps ∘ shuffleList Ps = id` over any commutative
ring `k`. -/
theorem alexanderWhitneyList_comp_shuffleList (Ps : List (EndoBimodule k)) :
    (alexanderWhitneyList Ps).comp (shuffleList Ps) =
      GComplex.Hom.id ((Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k)) :=
  GComplex.Hom.ext (LinearMap.ext (ezDeformationRetractList Ps).project_include)

/-- Pointwise strict section identity for `alexanderWhitneyList` and `shuffleList`. -/
theorem alexanderWhitneyList_shuffleList (Ps : List (EndoBimodule k))
    (z : ((Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k)).V) :
    (alexanderWhitneyList Ps).f ((shuffleList Ps).f z) = z :=
  (ezDeformationRetractList Ps).project_include z

/-- The multi-track cyclic Alexander–Whitney chain map is a quasi-isomorphism over any
commutative ring `k`. -/
theorem alexanderWhitneyList_quasiIso (Ps : List (EndoBimodule k)) :
    (alexanderWhitneyList Ps).QuasiIso :=
  (ezDeformationRetractList Ps).project_quasiIso

/-- The multi-track cyclic Eilenberg–Zilber shuffle chain map is a quasi-isomorphism over any
commutative ring `k`. -/
theorem shuffleList_quasiIso (Ps : List (EndoBimodule k)) :
    (shuffleList Ps).QuasiIso :=
  (ezDeformationRetractList Ps).embed_quasiIso

/-! ### Explicit `nil` and `cons` factorizations and length-zero insertions -/

theorem ezDeformationRetractList_nil :
    ezDeformationRetractList ([] : List (EndoBimodule k)) = unitTraceRetract k := rfl

theorem alexanderWhitneyList_nil :
    alexanderWhitneyList ([] : List (EndoBimodule k)) = unitTraceProject k := rfl

theorem shuffleList_nil :
    shuffleList ([] : List (EndoBimodule k)) = unitTraceEmbed k := rfl

theorem ezDeformationRetractList_cons (P : EndoBimodule k) (Ps : List (EndoBimodule k)) :
    ezDeformationRetractList (P :: Ps) =
      ((GComplex.DeformationRetract.id (complex P.2)).tensor
          (ezDeformationRetractList Ps)).comp
        (ezDeformationRetract P.2 (boxtimesList Ps).2) := rfl

/-- Factorization of `alexanderWhitneyList (P :: Ps)` through the binary map
`Trace.alexanderWhitney` and the tail map `alexanderWhitneyList Ps`. -/
theorem alexanderWhitneyList_cons (P : EndoBimodule k) (Ps : List (EndoBimodule k)) :
    alexanderWhitneyList (P :: Ps) =
      ((GComplex.Hom.id (complex P.2)).tensorMap (alexanderWhitneyList Ps)).comp
        (alexanderWhitney P.2 (boxtimesList Ps).2) := rfl

/-- Factorization of `shuffleList (P :: Ps)` through the binary map `Trace.shuffle`
and the tail map `shuffleList Ps`. -/
theorem shuffleList_cons (P : EndoBimodule k) (Ps : List (EndoBimodule k)) :
    shuffleList (P :: Ps) =
      (shuffle P.2 (boxtimesList Ps).2).comp
        ((GComplex.Hom.id (complex P.2)).tensorMap (shuffleList Ps)) := rfl

theorem shuffleList_cons_tmul (P : EndoBimodule k) (Ps : List (EndoBimodule k))
    (x : (complex P.2).V)
    (y : ((Ps.map fun Q => complex Q.2).foldr GComplex.tensor (GComplex.unit k)).V) :
    (shuffleList (P :: Ps)).f (x ⊗ₜ[k] y) =
      (shuffle P.2 (boxtimesList Ps).2).f (x ⊗ₜ[k] (shuffleList Ps).f y) := by
  change (shuffle P.2 (boxtimesList Ps).2).f
      (TensorProduct.map LinearMap.id (shuffleList Ps).f (x ⊗ₜ[k] y)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]

/-- Behavior of `alexanderWhitneyList []` on a length-zero scalar insertion. -/
theorem alexanderWhitneyList_insertZero_nil (a : (DGCat.scalar k).Obj) (r : k) :
    (alexanderWhitneyList ([] : List (EndoBimodule k))).f
      (insertZero (boxtimesList ([] : List (EndoBimodule k))).2 a r) = r :=
  unitTraceProjectMap_insertZero k a r

/-- Behavior of `shuffleList []` on a scalar. -/
theorem shuffleList_insertZero_nil (r : k) :
    (shuffleList ([] : List (EndoBimodule k))).f r =
      insertZero (boxtimesList ([] : List (EndoBimodule k))).2 (DGCat.scalarObj k) r := rfl

/-- Behavior of `alexanderWhitneyList (P :: Ps)` on a length-zero pure-tensor insertion. -/
theorem alexanderWhitneyList_insertZero_cons (P : EndoBimodule k) (Ps : List (EndoBimodule k))
    (a : P.1.Obj) (as : (boxtimesList Ps).1.Obj)
    (x : (P.2.obj a a).V) (xs : ((boxtimesList Ps).2.obj as as).V) :
    (alexanderWhitneyList (P :: Ps)).f
      (insertZero (boxtimesList (P :: Ps)).2 (a, as) (x ⊗ₜ[k] xs)) =
      insertZero P.2 a x ⊗ₜ[k]
        (alexanderWhitneyList Ps).f (insertZero (boxtimesList Ps).2 as xs) := by
  change TensorProduct.map LinearMap.id (alexanderWhitneyList Ps).f
      ((alexanderWhitney P.2 (boxtimesList Ps).2).f
        (insertZero (P.2.boxtimes (boxtimesList Ps).2) (a, as) (x ⊗ₜ[k] xs))) = _
  rw [alexanderWhitney_insertZero P.2 (boxtimesList Ps).2 a as x xs,
    TensorProduct.map_tmul, LinearMap.id_apply]

/-- A tuple of diagonal base objects and coefficients, one per endobimodule in `Ps`. -/
inductive DiagTuple : List (EndoBimodule k) → Type 1
  | nil (r : k) : DiagTuple []
  | cons {P : EndoBimodule k} {Ps : List (EndoBimodule k)}
      (a : P.1.Obj) (x : (P.2.obj a a).V) (xs : DiagTuple Ps) : DiagTuple (P :: Ps)

/-- The product base object in `(boxtimesList Ps).1` associated to a `DiagTuple Ps`. -/
def DiagTuple.obj : {Ps : List (EndoBimodule k)} → DiagTuple Ps → (boxtimesList Ps).1.Obj
  | [], .nil _ => DGCat.scalarObj k
  | _ :: _, .cons a _ xs => (a, xs.obj)

/-- The pure-tensor diagonal coefficient in `(boxtimesList Ps).2` associated to a `DiagTuple Ps`. -/
def DiagTuple.coeff :
    {Ps : List (EndoBimodule k)} → (t : DiagTuple Ps) →
      ((boxtimesList Ps).2.obj t.obj t.obj).V
  | [], .nil r => r
  | _ :: _, .cons _ x xs => x ⊗ₜ[k] xs.coeff

/-- The corresponding pure tensor of length-zero insertions in the factor tensor product. -/
def DiagTuple.tensorInsertZero :
    {Ps : List (EndoBimodule k)} → DiagTuple Ps →
      ((Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k)).V
  | [], .nil r => r
  | P :: _, .cons a x xs => insertZero P.2 a x ⊗ₜ[k] xs.tensorInsertZero

/-- On length-zero pure tensors of diagonal coefficients, `shuffleList Ps` sends
`t.tensorInsertZero` to `insertZero (boxtimesList Ps).2 t.obj t.coeff`. -/
theorem shuffleList_insertZero {Ps : List (EndoBimodule k)} (t : DiagTuple Ps) :
    (shuffleList Ps).f t.tensorInsertZero =
      insertZero (boxtimesList Ps).2 t.obj t.coeff := by
  induction t with
  | nil r => rfl
  | @cons P Ps a x xs ih =>
    change (shuffleList (P :: Ps)).f (insertZero P.2 a x ⊗ₜ[k] xs.tensorInsertZero) =
      insertZero (P.2.boxtimes (boxtimesList Ps).2) (a, xs.obj) (x ⊗ₜ[k] xs.coeff)
    rw [shuffleList_cons_tmul, ih, shuffle_insertZero]

/-- On length-zero pure tensors of diagonal coefficients, `alexanderWhitneyList Ps` sends
`insertZero (boxtimesList Ps).2 t.obj t.coeff` to `t.tensorInsertZero`. -/
theorem alexanderWhitneyList_insertZero {Ps : List (EndoBimodule k)} (t : DiagTuple Ps) :
    (alexanderWhitneyList Ps).f (insertZero (boxtimesList Ps).2 t.obj t.coeff) =
      t.tensorInsertZero := by
  rw [← shuffleList_insertZero t, alexanderWhitneyList_shuffleList]

/-! ### Section 3: Singleton, binary pair, and general `append` associativity -/

/-- Right-unit coefficient embedding `P → P ⊠ unitBimodule k` along `inrFunctor`. -/
def singletonInrCoefficient (P : EndoBimodule k) :
    Bimodule.Hom P.2
      (((boxtimesList [P]).2.restrictSource
          (DGCat.inrFunctor P.1 (DGCat.scalar k) (DGCat.scalarObj k))).restrictTarget
        (DGCat.inrFunctor P.1 (DGCat.scalar k) (DGCat.scalarObj k))) :=
  inrCoefficient P.2 (unitBimodule k) (DGCat.scalarObj k) (1 : k)
    (GComplex.mem_ofModule_deg_zero (k := k) k 1) rfl

/-- Singleton deformation retract `complex (boxtimesList [P]).2 → complex P.2`, obtained by
composing `ezDeformationRetractList [P]` with `GComplex.DeformationRetract.unitRight`. -/
def singletonTraceRetract (P : EndoBimodule k) :
    GComplex.DeformationRetract (complex (boxtimesList [P]).2) (complex P.2) :=
  (GComplex.DeformationRetract.unitRight (complex P.2)).comp (ezDeformationRetractList [P])

theorem singletonTraceRetract_project (P : EndoBimodule k) :
    (singletonTraceRetract P).project =
      (GComplex.DeformationRetract.unitRight (complex P.2)).project.comp
        (alexanderWhitneyList [P]) := rfl

/-- The inclusion of `singletonTraceRetract P` coincides strictly with `pushHom` of
`singletonInrCoefficient P`. -/
theorem singletonTraceRetract_embed (P : EndoBimodule k) :
    (singletonTraceRetract P).embed = pushHom (singletonInrCoefficient P) := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  change (shuffleList [P]).f (x ⊗ₜ[k] (1 : k)) = (pushHom (singletonInrCoefficient P)).f x
  rw [shuffleList_cons_tmul, shuffleList_insertZero_nil]
  exact shuffle_unitRight P.2 (unitBimodule k) (DGCat.scalarObj k) (1 : k)
    (GComplex.mem_ofModule_deg_zero (k := k) k 1) rfl x

/-- Strict section identity for `alexanderWhitneyList [P]` composed with `unitRight`
against `pushHom (singletonInrCoefficient P)`. -/
theorem alexanderWhitneyList_singleton_comp_inr (P : EndoBimodule k) :
    ((GComplex.DeformationRetract.unitRight (complex P.2)).project.comp
        (alexanderWhitneyList [P])).comp (pushHom (singletonInrCoefficient P)) =
      GComplex.Hom.id (complex P.2) := by
  rw [← singletonTraceRetract_embed P, ← singletonTraceRetract_project P]
  exact GComplex.Hom.ext (LinearMap.ext (singletonTraceRetract P).project_include)

/-- General cohomology compatibility lemma: if `f ∘ rA.embed = rB.embed ∘ g` on chains,
then `rB.project ∘ f = g ∘ rA.project` on cohomology over any commutative ring `k`. -/
private theorem retract_project_mapH_of_embed_comm {A A' B B' : GComplex k}
    (rA : GComplex.DeformationRetract A A') (rB : GComplex.DeformationRetract B B')
    (f : GComplex.Hom A B) (g : GComplex.Hom A' B')
    (h : f.comp rA.embed = rB.embed.comp g) (ξ : A.H) :
    rB.project.mapH (f.mapH ξ) = g.mapH (rA.project.mapH ξ) := by
  have he : rA.embed.mapH (rA.project.mapH ξ) = ξ := by
    obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
    rw [rA.project.mapH_cls, rA.embed.mapH_cls]
    symm
    apply A.cls_eq_of_sub_eq_d hx _ (rA.homotopy x)
    simpa only [hx, map_zero, add_zero] using rA.contract x
  have hp : ∀ η : B'.H, rB.project.mapH (rB.embed.mapH η) = η := fun η => by
    rw [← GComplex.Hom.mapH_comp]
    exact (GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id B') rB.project_include η).trans
      (GComplex.Hom.mapH_id B' η)
  calc
    rB.project.mapH (f.mapH ξ)
      = rB.project.mapH (f.mapH (rA.embed.mapH (rA.project.mapH ξ))) := by rw [he]
    _ = rB.project.mapH ((f.comp rA.embed).mapH (rA.project.mapH ξ)) := by
        rw [GComplex.Hom.mapH_comp]
    _ = rB.project.mapH ((rB.embed.comp g).mapH (rA.project.mapH ξ)) := by rw [h]
    _ = rB.project.mapH (rB.embed.mapH (g.mapH (rA.project.mapH ξ))) := by
        rw [GComplex.Hom.mapH_comp]
    _ = g.mapH (rA.project.mapH ξ) := hp _

/-- Binary pair retract `complex (boxtimesList [P, Q]).2 → (complex P.2).tensor (complex Q.2)`,
stripping the trailing `GComplex.unit k` via `unitRight`. -/
def pairTraceRetract (P Q : EndoBimodule k) :
    GComplex.DeformationRetract (complex (boxtimesList [P, Q]).2)
      ((complex P.2).tensor (complex Q.2)) :=
  ((GComplex.DeformationRetract.id (complex P.2)).tensor
      (GComplex.DeformationRetract.unitRight (complex Q.2))).comp
    (ezDeformationRetractList [P, Q])

/-- Canonical chain comparison `complex (P.2.boxtimes Q.2) → complex (boxtimesList [P, Q]).2`
combining right-unit insertion with bimodule reassociation. -/
def pairComparisonHom (P Q : EndoBimodule k) :
    GComplex.Hom (complex (P.2.boxtimes Q.2)) (complex (boxtimesList [P, Q]).2) :=
  (pushHom (P.2.boxtimesAssocHom Q.2 (unitBimodule k))).comp
    (pushHom (singletonInrCoefficient ⟨P.1.tensor Q.1, P.2.boxtimes Q.2⟩))

/-- `pairTraceRetract P Q` agrees strictly on `embed` with the binary `Trace.shuffle P.2 Q.2`
composed with `pairComparisonHom P Q`. -/
theorem pairTraceRetract_embed (P Q : EndoBimodule k) :
    (pairTraceRetract P Q).embed = (pairComparisonHom P Q).comp (shuffle P.2 Q.2) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
  change (shuffleList [P, Q]).f (x ⊗ₜ[k] (y ⊗ₜ[k] (1 : k))) =
    (pushHom (P.2.boxtimesAssocHom Q.2 (unitBimodule k))).f
      ((pushHom (singletonInrCoefficient ⟨P.1.tensor Q.1, P.2.boxtimes Q.2⟩)).f
        ((shuffle P.2 Q.2).f (x ⊗ₜ[k] y)))
  rw [shuffleList_cons_tmul, shuffleList_cons_tmul, shuffleList_insertZero_nil]
  change (shuffle P.2 (Q.2.boxtimes (unitBimodule k))).f
      (x ⊗ₜ[k] (shuffle Q.2 (unitBimodule k)).f
        (y ⊗ₜ[k] insertZero (unitBimodule k) (DGCat.scalarObj k) (1 : k))) = _
  rw [← shuffle_assoc P.2 Q.2 (unitBimodule k) x y
      (insertZero (unitBimodule k) (DGCat.scalarObj k) (1 : k))]
  congr 1
  exact shuffle_unitRight (P.2.boxtimes Q.2) (unitBimodule k) (DGCat.scalarObj k) (1 : k)
    (GComplex.mem_ofModule_deg_zero (k := k) k 1) rfl ((shuffle P.2 Q.2).f (x ⊗ₜ[k] y))

/-- On cohomology, `(pairTraceRetract P Q).project` composed with `pairComparisonHom P Q`
coincides with the binary `Trace.alexanderWhitney P.2 Q.2`. -/
theorem pairTraceRetract_project_mapH (P Q : EndoBimodule k)
    (ξ : (complex (P.2.boxtimes Q.2)).H) :
    (pairTraceRetract P Q).project.mapH ((pairComparisonHom P Q).mapH ξ) =
      (alexanderWhitney P.2 Q.2).mapH ξ := by
  have h := retract_project_mapH_of_embed_comm
    (ezDeformationRetract P.2 Q.2) (pairTraceRetract P Q)
    (pairComparisonHom P Q) (GComplex.Hom.id ((complex P.2).tensor (complex Q.2)))
    (by
      change (pairComparisonHom P Q).comp (shuffle P.2 Q.2) = _
      rw [← pairTraceRetract_embed P Q]
      exact GComplex.Hom.ext (LinearMap.ext fun _ => rfl))
    ξ
  exact h.trans (GComplex.Hom.mapH_id _ _)

/-! #### General list concatenation associativity (`Ps ++ Qs`) -/

/-- Drop the left scalar dg category `(DGCat.scalar k).tensor C → C`. -/
def scalarLeftDropFunctor (C : DGCat k) :
    DGFunctor ((DGCat.scalar k).tensor C) C where
  obj x := x.2
  map x y := GComplex.scalarLeft (C.Hom x.2 y.2)
  map_id x := by
    change (1 : k) • C.id x.2 = C.id x.2
    exact one_smul k _
  map_comp x y z f g := by
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    rcases z with ⟨z₁, z₂⟩
    let F := (GComplex.scalarLeft (C.Hom x₂ z₂)).f ∘ₗ
      (((DGCat.scalar k).tensor C).comp (x₁, x₂) (y₁, y₂) (z₁, z₂)).f
    let G := (C.comp x₂ y₂ z₂).f ∘ₗ
      TensorProduct.map (GComplex.scalarLeft (C.Hom y₂ z₂)).f
        (GComplex.scalarLeft (C.Hom x₂ y₂)).f
    suffices h : F = G from LinearMap.congr_fun h (g ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (GComplex.unit k) (C.Hom y₂ z₂)
      (GComplex.unit k) (C.Hom x₂ y₂)
      fun _ _ hg₂ _ hf₁ _ _ _ (r₂ : k) g₂ (r₁ : k) f₂ _ hg₂_mem hf₁_mem _ => ?_
    change (GComplex.scalarLeft (C.Hom x₂ z₂)).f
        ((((DGCat.scalar k).tensor C).comp (x₁, x₂) (y₁, y₂) (z₁, z₂)).f
          ((r₂ ⊗ₜ[k] g₂) ⊗ₜ[k] (r₁ ⊗ₜ[k] f₂))) =
      (C.comp x₂ y₂ z₂).f ((r₂ • g₂) ⊗ₜ[k] (r₁ • f₂))
    rw [DGCat.tensor_comp_tmul (DGCat.scalar k) C (x₁, x₂) (y₁, y₂) (z₁, z₂) r₂ f₂ hg₂_mem hf₁_mem]
    by_cases h0 : hf₁ = 0
    · subst h0
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      change (r₂ * r₁) • (C.comp x₂ y₂ z₂).f (g₂ ⊗ₜ[k] f₂) =
        (C.comp x₂ y₂ z₂).f ((r₂ • g₂) ⊗ₜ[k] (r₁ • f₂))
      have hsmul : (r₂ • g₂) ⊗ₜ[k] (r₁ • f₂) = (r₂ * r₁) • (g₂ ⊗ₜ[k] f₂) :=
        calc (r₂ • g₂) ⊗ₜ[k] (r₁ • f₂)
            = r₂ • (g₂ ⊗ₜ[k] (r₁ • f₂)) := (TensorProduct.smul_tmul' r₂ g₂ (r₁ • f₂)).symm
          _ = r₂ • (r₁ • (g₂ ⊗ₜ[k] f₂)) := congrArg (r₂ • ·) (TensorProduct.tmul_smul r₁ g₂ f₂)
          _ = (r₂ * r₁) • (g₂ ⊗ₜ[k] f₂) := (mul_smul r₂ r₁ (g₂ ⊗ₜ[k] f₂)).symm
      exact (map_smul (C.comp x₂ y₂ z₂).f (r₂ * r₁) (g₂ ⊗ₜ[k] f₂)).symm.trans
        (congrArg (C.comp x₂ y₂ z₂).f hsmul.symm)
    · have hr₁ : r₁ = 0 :=
        GComplex.eq_zero_of_mem_ofModule_deg k (fun e => h0 e.1) hf₁_mem
      subst hr₁
      change (GComplex.scalarLeft (C.Hom x₂ z₂)).f
          ((Int.negOnePow (hg₂ * hf₁) : ℤ) •
            ((r₂ * (0 : k)) ⊗ₜ[k] (C.comp x₂ y₂ z₂).f (g₂ ⊗ₜ[k] f₂))) =
        (C.comp x₂ y₂ z₂).f ((r₂ • g₂) ⊗ₜ[k] ((0 : k) • f₂))
      simp only [mul_zero, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        smul_zero, map_zero]

/-- Drop the left scalar unit bimodule `(unitBimodule k).boxtimes Q → Q` along
`scalarLeftDropFunctor`. -/
def scalarLeftDropCoefficient {C : DGCat k} (Q : Bimodule C C) :
    Bimodule.Hom ((unitBimodule k).boxtimes Q)
      ((Q.restrictSource (scalarLeftDropFunctor C)).restrictTarget (scalarLeftDropFunctor C)) where
  app a b := GComplex.scalarLeft (Q.obj a.2 b.2)
  natural_right a b d x f := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    rcases d with ⟨d₁, d₂⟩
    let F := (GComplex.scalarLeft (Q.obj a₂ d₂)).f ∘ₗ
      ((((unitBimodule k).boxtimes Q).right (d₁, d₂)).act (a₁, a₂) (b₁, b₂)).f
    let G := ((Q.right d₂).act a₂ b₂).f ∘ₗ
      TensorProduct.map (GComplex.scalarLeft (Q.obj b₂ d₂)).f
        (GComplex.scalarLeft (C.Hom a₂ b₂)).f
    suffices h : F = G from LinearMap.congr_fun h (x ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (GComplex.unit k) (Q.obj b₂ d₂)
      (GComplex.unit k) (C.Hom a₂ b₂)
      fun _ _ hx₂ _ hf₁ _ _ _ (r₁ : k) x₂ (r₂ : k) f₂ _ hx₂_mem hf₁_mem _ => ?_
    change (GComplex.scalarLeft (Q.obj a₂ d₂)).f
        ((boxtimesRightActHom ((unitBimodule k).right d₁) (Q.right d₂) (a₁, a₂) (b₁, b₂)).f
          ((r₁ ⊗ₜ[k] x₂) ⊗ₜ[k] (r₂ ⊗ₜ[k] f₂))) =
      ((Q.right d₂).act a₂ b₂).f ((r₁ • x₂) ⊗ₜ[k] (r₂ • f₂))
    rw [boxtimesRightActHom_tmul ((unitBimodule k).right d₁) (Q.right d₂) (a₁, a₂) (b₁, b₂)
      r₁ f₂ hx₂_mem hf₁_mem]
    by_cases h0 : hf₁ = 0
    · subst h0
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      change (r₁ * r₂) • ((Q.right d₂).act a₂ b₂).f (x₂ ⊗ₜ[k] f₂) =
        ((Q.right d₂).act a₂ b₂).f ((r₁ • x₂) ⊗ₜ[k] (r₂ • f₂))
      have hsmul : (r₁ • x₂) ⊗ₜ[k] (r₂ • f₂) = (r₁ * r₂) • (x₂ ⊗ₜ[k] f₂) :=
        calc (r₁ • x₂) ⊗ₜ[k] (r₂ • f₂)
            = r₁ • (x₂ ⊗ₜ[k] (r₂ • f₂)) := (TensorProduct.smul_tmul' r₁ x₂ (r₂ • f₂)).symm
          _ = r₁ • (r₂ • (x₂ ⊗ₜ[k] f₂)) := congrArg (r₁ • ·) (TensorProduct.tmul_smul r₂ x₂ f₂)
          _ = (r₁ * r₂) • (x₂ ⊗ₜ[k] f₂) := (mul_smul r₁ r₂ (x₂ ⊗ₜ[k] f₂)).symm
      exact (map_smul ((Q.right d₂).act a₂ b₂).f (r₁ * r₂) (x₂ ⊗ₜ[k] f₂)).symm.trans
        (congrArg ((Q.right d₂).act a₂ b₂).f hsmul.symm)
    · have hr₂ : r₂ = 0 :=
        GComplex.eq_zero_of_mem_ofModule_deg k (fun e => h0 e.1) hf₁_mem
      subst hr₂
      change (GComplex.scalarLeft (Q.obj a₂ d₂)).f
          ((Int.negOnePow (hx₂ * hf₁) : ℤ) •
            ((r₁ * (0 : k)) ⊗ₜ[k] ((Q.right d₂).act a₂ b₂).f (x₂ ⊗ₜ[k] f₂))) =
        ((Q.right d₂).act a₂ b₂).f ((r₁ • x₂) ⊗ₜ[k] ((0 : k) • f₂))
      simp only [mul_zero, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        smul_zero, map_zero]
  natural_left c d e g x := by
    rcases c with ⟨c₁, c₂⟩
    rcases d with ⟨d₁, d₂⟩
    rcases e with ⟨e₁, e₂⟩
    let F := (GComplex.scalarLeft (Q.obj c₂ e₂)).f ∘ₗ
      (((unitBimodule k).boxtimes Q).act (c₁, c₂) (d₁, d₂) (e₁, e₂)).f
    let G := (Q.act c₂ d₂ e₂).f ∘ₗ
      TensorProduct.map (GComplex.scalarLeft (C.Hom d₂ e₂)).f
        (GComplex.scalarLeft (Q.obj c₂ d₂)).f
    suffices h : F = G from LinearMap.congr_fun h (g ⊗ₜ[k] x)
    refine GComplex.tensor_hom_ext₂ (GComplex.unit k) (C.Hom d₂ e₂)
      (GComplex.unit k) (Q.obj c₂ d₂)
      fun _ _ hg₂ _ hx₁ _ _ _ (r₁ : k) g₂ (r₂ : k) x₂ _ hg₂_mem hx₁_mem _ => ?_
    change (GComplex.scalarLeft (Q.obj c₂ e₂)).f
        ((boxtimesActHom ((unitBimodule k).left c₁) (Q.left c₂) (d₁, d₂) (e₁, e₂)).f
          ((r₁ ⊗ₜ[k] g₂) ⊗ₜ[k] (r₂ ⊗ₜ[k] x₂))) =
      (Q.act c₂ d₂ e₂).f ((r₁ • g₂) ⊗ₜ[k] (r₂ • x₂))
    rw [boxtimesActHom_tmul ((unitBimodule k).left c₁) (Q.left c₂) (d₁, d₂) (e₁, e₂)
      r₁ x₂ hg₂_mem hx₁_mem]
    by_cases h0 : hx₁ = 0
    · subst h0
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      change (r₁ * r₂) • (Q.act c₂ d₂ e₂).f (g₂ ⊗ₜ[k] x₂) =
        (Q.act c₂ d₂ e₂).f ((r₁ • g₂) ⊗ₜ[k] (r₂ • x₂))
      have hsmul : (r₁ • g₂) ⊗ₜ[k] (r₂ • x₂) = (r₁ * r₂) • (g₂ ⊗ₜ[k] x₂) :=
        calc (r₁ • g₂) ⊗ₜ[k] (r₂ • x₂)
            = r₁ • (g₂ ⊗ₜ[k] (r₂ • x₂)) := (TensorProduct.smul_tmul' r₁ g₂ (r₂ • x₂)).symm
          _ = r₁ • (r₂ • (g₂ ⊗ₜ[k] x₂)) := congrArg (r₁ • ·) (TensorProduct.tmul_smul r₂ g₂ x₂)
          _ = (r₁ * r₂) • (g₂ ⊗ₜ[k] x₂) := (mul_smul r₁ r₂ (g₂ ⊗ₜ[k] x₂)).symm
      exact (map_smul (Q.act c₂ d₂ e₂).f (r₁ * r₂) (g₂ ⊗ₜ[k] x₂)).symm.trans
        (congrArg (Q.act c₂ d₂ e₂).f hsmul.symm)
    · have hr₂ : r₂ = 0 :=
        GComplex.eq_zero_of_mem_ofModule_deg k (fun e => h0 e.1) hx₁_mem
      subst hr₂
      change (GComplex.scalarLeft (Q.obj c₂ e₂)).f
          ((Int.negOnePow (hg₂ * hx₁) : ℤ) •
            ((r₁ * (0 : k)) ⊗ₜ[k] (Q.act c₂ d₂ e₂).f (g₂ ⊗ₜ[k] x₂))) =
        (Q.act c₂ d₂ e₂).f ((r₁ • g₂) ⊗ₜ[k] ((0 : k) • x₂))
      simp only [mul_zero, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        smul_zero, map_zero]

private theorem scalarLeftDropFunctor_comp_inl (C : DGCat k) :
    (scalarLeftDropFunctor C).compFunctor
        (DGCat.inlFunctor (DGCat.scalar k) C (DGCat.scalarObj k)) =
      DGFunctor.id C := by
  cases C with
  | mk Obj Hom comp id id_deg id_closed id_comp comp_id assoc =>
    simp only [DGFunctor.compFunctor, DGFunctor.id, scalarLeftDropFunctor, DGCat.inlFunctor]
    congr 1
    funext a b
    refine GComplex.Hom.ext (LinearMap.ext fun f => ?_)
    change (1 : k) • f = f
    exact one_smul k f

/-- Reassociation dg functor
`(boxtimesList Ps).1.tensor (boxtimesList Qs).1 → (boxtimesList (Ps ++ Qs)).1`. -/
def boxtimesAppendFunctor :
    (Ps Qs : List (EndoBimodule k)) →
      DGFunctor ((boxtimesList Ps).1.tensor (boxtimesList Qs).1) (boxtimesList (Ps ++ Qs)).1
  | [], Qs => scalarLeftDropFunctor (boxtimesList Qs).1
  | P :: Ps, Qs =>
      ((DGFunctor.id P.1).tensor (boxtimesAppendFunctor Ps Qs)).compFunctor
        (DGCat.tensorAssocFunctor P.1 (boxtimesList Ps).1 (boxtimesList Qs).1)

/-- Reassociation bimodule map
`(boxtimesList Ps).2.boxtimes (boxtimesList Qs).2 → (boxtimesList (Ps ++ Qs)).2`
along `boxtimesAppendFunctor Ps Qs`. -/
def boxtimesAppendHom :
    (Ps Qs : List (EndoBimodule k)) →
      Bimodule.Hom ((boxtimesList Ps).2.boxtimes (boxtimesList Qs).2)
        (((boxtimesList (Ps ++ Qs)).2.restrictSource (boxtimesAppendFunctor Ps Qs)).restrictTarget
          (boxtimesAppendFunctor Ps Qs))
  | [], Qs => scalarLeftDropCoefficient (boxtimesList Qs).2
  | P :: Ps, Qs =>
      compPushCoefficient (P.2.boxtimesAssocHom (boxtimesList Ps).2 (boxtimesList Qs).2)
        ((idPushCoefficient P.2).boxtimesAlong (DGFunctor.id P.1)
          (boxtimesAppendFunctor Ps Qs) (boxtimesAppendHom Ps Qs))

/-- Canonical reassociation chain map on iterated factor-trace tensor products under `Ps ++ Qs`. -/
def tensorAppendHom :
    (Ps Qs : List (EndoBimodule k)) →
      GComplex.Hom
        (((Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k)).tensor
          ((Qs.map fun Q => complex Q.2).foldr GComplex.tensor (GComplex.unit k)))
        (((Ps ++ Qs).map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k))
  | [], Qs => GComplex.scalarLeft ((Qs.map fun (Q : EndoBimodule k) => complex Q.2).foldr
      GComplex.tensor (GComplex.unit k))
  | P :: Ps, Qs =>
      ((GComplex.Hom.id (complex P.2)).tensorMap (tensorAppendHom Ps Qs)).comp
        (GComplex.tensorAssoc (complex P.2)
          ((Ps.map fun (R : EndoBimodule k) => complex R.2).foldr GComplex.tensor (GComplex.unit k))
          ((Qs.map fun (R : EndoBimodule k) => complex R.2).foldr GComplex.tensor
            (GComplex.unit k)))

/-- General associativity of `shuffleList` under list concatenation `Ps ++ Qs` over any
commutative ring `k`. -/
theorem shuffleList_append (Ps Qs : List (EndoBimodule k)) :
    (pushHom (boxtimesAppendHom Ps Qs)).comp
        ((shuffle (boxtimesList Ps).2 (boxtimesList Qs).2).comp
          ((shuffleList Ps).tensorMap (shuffleList Qs))) =
      (shuffleList (Ps ++ Qs)).comp (tensorAppendHom Ps Qs) := by
  induction Ps with
  | nil =>
    refine GComplex.Hom.ext (TensorProduct.ext' fun (r : k) y => ?_)
    change (pushHom (scalarLeftDropCoefficient (boxtimesList Qs).2)).f
        ((shuffle (unitBimodule k) (boxtimesList Qs).2).f
          (insertZero (unitBimodule k) (DGCat.scalarObj k) r ⊗ₜ[k] (shuffleList Qs).f y)) =
      (shuffleList Qs).f (r • y)
    have hr : insertZero (unitBimodule k) (DGCat.scalarObj k) r =
        r • insertZero (unitBimodule k) (DGCat.scalarObj k) (1 : k) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have htmul :
        (r • insertZero (unitBimodule k) (DGCat.scalarObj k) (1 : k)) ⊗ₜ[k] (shuffleList Qs).f y =
          r • (insertZero (unitBimodule k) (DGCat.scalarObj k) (1 : k) ⊗ₜ[k]
            (shuffleList Qs).f y) :=
      TensorProduct.smul_tmul' r _ _
    rw [hr]
    refine (congrArg (pushHom (scalarLeftDropCoefficient (boxtimesList Qs).2)).f
      (congrArg (shuffle (unitBimodule k) (boxtimesList Qs).2).f htmul)).trans ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    rw [shuffle_unitLeft (unitBimodule k) (boxtimesList Qs).2 (DGCat.scalarObj k) (1 : k)
      (GComplex.mem_ofModule_deg_zero (k := k) k 1) rfl ((shuffleList Qs).f y)]
    rw [← LinearMap.comp_apply,
      show (pushHom (scalarLeftDropCoefficient (boxtimesList Qs).2)).f ∘ₗ
          (pushHom (inlCoefficient (unitBimodule k) (boxtimesList Qs).2
            (DGCat.scalarObj k) (1 : k) (GComplex.mem_ofModule_deg_zero (k := k) k 1) rfl)).f =
        (pushHom (compPushCoefficient
          (inlCoefficient (unitBimodule k) (boxtimesList Qs).2
            (DGCat.scalarObj k) (1 : k) (GComplex.mem_ofModule_deg_zero (k := k) k 1) rfl)
          (scalarLeftDropCoefficient (boxtimesList Qs).2))).f from
        congrArg GComplex.Hom.f (pushHom_comp _ _).symm]
    refine pushHom_id_of_components
      ((scalarLeftDropFunctor (boxtimesList Qs).1).compFunctor
        (DGCat.inlFunctor (DGCat.scalar k) (boxtimesList Qs).1 (DGCat.scalarObj k)))
      (scalarLeftDropFunctor_comp_inl (boxtimesList Qs).1)
      (boxtimesList Qs).2 _ (fun a b m => ?_) ((shuffleList Qs).f y)
    have hcast : ∀ (F : DGFunctor (boxtimesList Qs).1 (boxtimesList Qs).1)
        (h : F = DGFunctor.id (boxtimesList Qs).1)
        (x : ((boxtimesList Qs).2.obj (F.obj a) (F.obj b)).V)
        (y : ((boxtimesList Qs).2.obj a b).V), HEq x y →
        cast (congrArg (fun G => ((boxtimesList Qs).2.obj (G.obj a) (G.obj b)).V) h) x = y := by
      intro F h x y hxy; subst h; exact eq_of_heq hxy
    exact hcast _ (scalarLeftDropFunctor_comp_inl (boxtimesList Qs).1) _ m
      (heq_of_eq (show (1 : k) • m = m from one_smul k m))
  | cons P Ps ih =>
    refine GComplex.Hom.ext (TensorProduct.ext' fun xxs ys => ?_)
    let A := complex P.2
    let B := (Ps.map fun R => complex R.2).foldr GComplex.tensor (GComplex.unit k)
    let C := (Qs.map fun R => complex R.2).foldr GComplex.tensor (GComplex.unit k)
    let F := (pushHom (boxtimesAppendHom (P :: Ps) Qs)).f ∘ₗ
      (shuffle (boxtimesList (P :: Ps)).2 (boxtimesList Qs).2).f ∘ₗ
      (TensorProduct.mk k (complex (boxtimesList (P :: Ps)).2).V
        (complex (boxtimesList Qs).2).V).flip ((shuffleList Qs).f ys) ∘ₗ
      (shuffleList (P :: Ps)).f
    let G := (shuffleList ((P :: Ps) ++ Qs)).f ∘ₗ
      (tensorAppendHom (P :: Ps) Qs).f ∘ₗ
      (TensorProduct.mk k (A.tensor B).V C.V).flip ys
    suffices h : F = G from LinearMap.congr_fun h xxs
    refine TensorProduct.ext' fun x xs => ?_
    change (pushHom (compPushCoefficient
        (P.2.boxtimesAssocHom (boxtimesList Ps).2 (boxtimesList Qs).2)
        ((idPushCoefficient P.2).boxtimesAlong (DGFunctor.id P.1)
          (boxtimesAppendFunctor Ps Qs) (boxtimesAppendHom Ps Qs)))).f
        ((shuffle (P.2.boxtimes (boxtimesList Ps).2) (boxtimesList Qs).2).f
          ((shuffleList (P :: Ps)).f (x ⊗ₜ[k] xs) ⊗ₜ[k] (shuffleList Qs).f ys)) =
      (shuffleList (P :: (Ps ++ Qs))).f
        (x ⊗ₜ[k] (tensorAppendHom Ps Qs).f (xs ⊗ₜ[k] ys))
    rw [pushHom_comp]
    change (pushHom ((idPushCoefficient P.2).boxtimesAlong (DGFunctor.id P.1)
          (boxtimesAppendFunctor Ps Qs) (boxtimesAppendHom Ps Qs))).f
        ((pushHom (P.2.boxtimesAssocHom (boxtimesList Ps).2 (boxtimesList Qs).2)).f
          ((shuffle (P.2.boxtimes (boxtimesList Ps).2) (boxtimesList Qs).2).f
            ((shuffleList (P :: Ps)).f (x ⊗ₜ[k] xs) ⊗ₜ[k] (shuffleList Qs).f ys))) =
      (shuffleList (P :: (Ps ++ Qs))).f
        (x ⊗ₜ[k] (tensorAppendHom Ps Qs).f (xs ⊗ₜ[k] ys))
    rw [shuffleList_cons_tmul,
      shuffle_assoc P.2 (boxtimesList Ps).2 (boxtimesList Qs).2 x
        ((shuffleList Ps).f xs) ((shuffleList Qs).f ys),
      shuffle_natural (DGFunctor.id P.1) (boxtimesAppendFunctor Ps Qs)
        (idPushCoefficient P.2) (boxtimesAppendHom Ps Qs),
      pushHom_id, shuffleList_cons_tmul]
    change (shuffle P.2 (boxtimesList (Ps ++ Qs)).2).f
        (x ⊗ₜ[k] (pushHom (boxtimesAppendHom Ps Qs)).f
          ((shuffle (boxtimesList Ps).2 (boxtimesList Qs).2).f
            ((shuffleList Ps).f xs ⊗ₜ[k] (shuffleList Qs).f ys))) = _
    congr 2
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f ih) (xs ⊗ₜ[k] ys)

/-- On cohomology, `alexanderWhitneyList (Ps ++ Qs)` is associative under `boxtimesAppendHom`
and `tensorAppendHom` over any commutative ring `k`. -/
theorem alexanderWhitneyList_append_mapH (Ps Qs : List (EndoBimodule k))
    (ξ : (complex ((boxtimesList Ps).2.boxtimes (boxtimesList Qs).2)).H) :
    (alexanderWhitneyList (Ps ++ Qs)).mapH ((pushHom (boxtimesAppendHom Ps Qs)).mapH ξ) =
      (tensorAppendHom Ps Qs).mapH
        ((((alexanderWhitneyList Ps).tensorMap (alexanderWhitneyList Qs)).comp
          (alexanderWhitney (boxtimesList Ps).2 (boxtimesList Qs).2)).mapH ξ) := by
  let rA := ((ezDeformationRetractList Ps).tensor (ezDeformationRetractList Qs)).comp
    (ezDeformationRetract (boxtimesList Ps).2 (boxtimesList Qs).2)
  exact retract_project_mapH_of_embed_comm rA (ezDeformationRetractList (Ps ++ Qs))
    (pushHom (boxtimesAppendHom Ps Qs)) (tensorAppendHom Ps Qs)
    (shuffleList_append Ps Qs) ξ

end MultiTrack

/-! ### Section 4: Field-coefficient `PlanarHom.trackTensor` transport (X l.4115–4130) -/

section FieldTransport

variable {k : Type} [Field k]

/-- Definitional identification of the multi-track target with `PlanarHom.trackTensor`. -/
theorem trackTensor_eq_foldr (Ps : List (EndoBimodule k)) :
    PlanarHom.trackTensor k (Ps.map fun P => complex P.2) =
      (Ps.map fun P => complex P.2).foldr GComplex.tensor (GComplex.unit k) := rfl

/-- The multi-track Eilenberg–Zilber deformation retract landing directly in
`PlanarHom.trackTensor` (X l.4115–4127). -/
def ezDeformationRetractTrackTensor (Ps : List (EndoBimodule k)) :
    GComplex.DeformationRetract (complex (boxtimesList Ps).2)
      (PlanarHom.trackTensor k (Ps.map fun P => complex P.2)) :=
  ezDeformationRetractList Ps

/-- `complex (boxtimesList Ps).2` is quasi-isomorphic to
`PlanarHom.trackTensor k (Ps.map fun P => complex P.2)`. -/
theorem quasiIsomorphic_trackTensor (Ps : List (EndoBimodule k)) :
    (complex (boxtimesList Ps).2).QuasiIsomorphic
      (PlanarHom.trackTensor k (Ps.map fun P => complex P.2)) :=
  ⟨complex (boxtimesList Ps).2, GComplex.Hom.id _, alexanderWhitneyList Ps,
    ⟨fun _ _ h => by simpa only [GComplex.Hom.mapH_id] using h,
     fun ξ => ⟨ξ, GComplex.Hom.mapH_id _ ξ⟩⟩,
    alexanderWhitneyList_quasiIso Ps⟩

/-- Tensor product preserves chain support in `h ≤ 0`. -/
private theorem tensor_deg_h {A B : GComplex k}
    (hA : ∀ h q : ℤ, 0 < h → A.deg h q = ⊥)
    (hB : ∀ h q : ℤ, 0 < h → B.deg h q = ⊥)
    (h q : ℤ) (hh : 0 < h) : (A.tensor B).deg h q = ⊥ := by
  rw [eq_bot_iff]
  refine GComplex.tensorDeg_le A B (S := ⊥) fun a b x y hx hy => ?_
  by_cases ha : 0 < a
  · rw [hA a b ha, Submodule.mem_bot] at hx
    rw [hx, TensorProduct.zero_tmul]
    exact zero_mem _
  · rw [hB (h - a) (q - b) (by omega), Submodule.mem_bot] at hy
    rw [hy, TensorProduct.tmul_zero]
    exact zero_mem _

/-- Tensor product preserves chain support in `δ = h + q ≥ 0`. -/
private theorem tensor_deg_delta {A B : GComplex k}
    (hA : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥)
    (hB : ∀ h q : ℤ, h + q < 0 → B.deg h q = ⊥)
    (h q : ℤ) (hδ : h + q < 0) : (A.tensor B).deg h q = ⊥ := by
  rw [eq_bot_iff]
  refine GComplex.tensorDeg_le A B (S := ⊥) fun a b x y hx hy => ?_
  by_cases ha : a + b < 0
  · rw [hA a b ha, Submodule.mem_bot] at hx
    rw [hx, TensorProduct.zero_tmul]
    exact zero_mem _
  · rw [hB (h - a) (q - b) (by omega), Submodule.mem_bot] at hy
    rw [hy, TensorProduct.tmul_zero]
    exact zero_mem _

/-- For complexes supported in `h ≤ 0` and `δ = h + q ≥ 0`, the `(0, 0)` chain space of
`A.tensor B` is canonically isomorphic to `(A.deg 0 0) ⊗[k] (B.deg 0 0)`. -/
def tensorDegZeroEquiv {A B : GComplex k}
    (hAh : ∀ h q : ℤ, 0 < h → A.deg h q = ⊥)
    (hAδ : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥)
    (hBh : ∀ h q : ℤ, 0 < h → B.deg h q = ⊥)
    (hBδ : ∀ h q : ℤ, h + q < 0 → B.deg h q = ⊥) :
    ↥((A.tensor B).deg 0 0) ≃ₗ[k] ↥(A.deg 0 0) ⊗[k] ↥(B.deg 0 0) := by
  let pA : A.V →ₗ[k] ↥(A.deg 0 0) :=
    (A.proj (0, 0)).codRestrict (A.deg 0 0) (fun x => A.proj_mem (0, 0) x)
  let pB : B.V →ₗ[k] ↥(B.deg 0 0) :=
    (B.proj (0, 0)).codRestrict (B.deg 0 0) (fun y => B.proj_mem (0, 0) y)
  let toFun : ↥((A.tensor B).deg 0 0) →ₗ[k] ↥(A.deg 0 0) ⊗[k] ↥(B.deg 0 0) :=
    TensorProduct.map pA pB ∘ₗ ((A.tensor B).deg 0 0).subtype
  let invFun : ↥(A.deg 0 0) ⊗[k] ↥(B.deg 0 0) →ₗ[k] ↥((A.tensor B).deg 0 0) :=
    (TensorProduct.map (A.deg 0 0).subtype (B.deg 0 0).subtype).codRestrict
      ((A.tensor B).deg 0 0) (fun z => by
        refine TensorProduct.inductionOn z (fun x y => ?_)
          (fun _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
        exact GComplex.tmul_mem_tensorDeg A B x.property y.property (add_zero 0) (add_zero 0))
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · refine TensorProduct.ext' fun x y => ?_
    change TensorProduct.map pA pB (x.val ⊗ₜ[k] y.val) = x ⊗ₜ[k] y
    rw [TensorProduct.map_tmul]
    congr 1
    · exact Subtype.ext (A.proj_of_mem (0, 0) x.property)
    · exact Subtype.ext (B.proj_of_mem (0, 0) y.property)
  · refine LinearMap.ext fun z => Subtype.ext ?_
    change (TensorProduct.map (A.deg 0 0).subtype (B.deg 0 0).subtype)
        (TensorProduct.map pA pB z.val) = z.val
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hcomp :
        TensorProduct.map ((A.deg 0 0).subtype ∘ₗ pA) ((B.deg 0 0).subtype ∘ₗ pB) =
          TensorProduct.map (A.proj (0, 0)) (B.proj (0, 0)) := rfl
    rw [hcomp]
    refine (GComplex.tensorDeg_le A B (h := 0) (q := 0)
      (S := LinearMap.eqLocus (TensorProduct.map (A.proj (0, 0)) (B.proj (0, 0))) LinearMap.id)
      fun a b x y hx hy => ?_) z.property
    change A.proj (0, 0) x ⊗ₜ[k] B.proj (0, 0) y = x ⊗ₜ[k] y
    by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [sub_zero] at hy
      rw [A.proj_of_mem (0, 0) hx, B.proj_of_mem (0, 0) hy]
    · by_cases ha : 0 < a
      · rw [hAh a b ha, Submodule.mem_bot] at hx
        rw [hx, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
      · by_cases hb : 0 < 0 - a
        · rw [hBh (0 - a) (0 - b) hb, Submodule.mem_bot] at hy
          rw [hy, map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
        · by_cases hδa : a + b < 0
          · rw [hAδ a b hδa, Submodule.mem_bot] at hx
            rw [hx, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
          · have hδb : (0 - a) + (0 - b) < 0 := by omega
            rw [hBδ (0 - a) (0 - b) hδb, Submodule.mem_bot] at hy
            rw [hy, map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]

/-- `PlanarHom.trackTensor` preserves chain support in `h ≤ 0`. -/
theorem trackTensor_deg_h (Cs : List (GComplex k))
    (hH : ∀ C ∈ Cs, ∀ h q : ℤ, 0 < h → C.deg h q = ⊥) :
    ∀ h q : ℤ, 0 < h → (PlanarHom.trackTensor k Cs).deg h q = ⊥ := by
  induction Cs with
  | nil =>
    intro h q hh
    change (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) = ⊥
    exact ite_eq_right (fun e => by omega)
  | cons A Bs ih =>
    have hA : ∀ h q : ℤ, 0 < h → A.deg h q = ⊥ := hH A (by simp)
    have hBs : ∀ h q : ℤ, 0 < h → (PlanarHom.trackTensor k Bs).deg h q = ⊥ :=
      ih (fun C hC => hH C (by simp [hC]))
    exact tensor_deg_h hA hBs

/-- `PlanarHom.trackTensor` preserves chain support in `δ = h + q ≥ 0`. -/
theorem trackTensor_deg_delta (Cs : List (GComplex k))
    (hδ : ∀ C ∈ Cs, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) :
    ∀ h q : ℤ, h + q < 0 → (PlanarHom.trackTensor k Cs).deg h q = ⊥ := by
  induction Cs with
  | nil =>
    intro h q hh
    change (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) = ⊥
    exact ite_eq_right (fun e => by omega)
  | cons A Bs ih =>
    have hA : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥ := hδ A (by simp)
    have hBs : ∀ h q : ℤ, h + q < 0 → (PlanarHom.trackTensor k Bs).deg h q = ⊥ :=
      ih (fun C hC => hδ C (by simp [hC]))
    exact tensor_deg_delta hA hBs

/-- `PlanarHom.trackTensor` preserves `GComplex.BrundanStroppelBound` for any finite list of
complexes supported in `δ = h + q ≥ 0` (X l.4115–4127). -/
theorem trackTensor_brundanStroppelBound (Cs : List (GComplex k))
    (hδ : ∀ C ∈ Cs, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥)
    (hBS : ∀ C ∈ Cs, C.BrundanStroppelBound) :
    (PlanarHom.trackTensor k Cs).BrundanStroppelBound := by
  induction Cs with
  | nil =>
    intro h q _ hh x hx _
    have hbot : (GComplex.unit k).deg h q = ⊥ := by
      change (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) = ⊥
      exact ite_eq_right (fun e => by omega)
    change x ∈ (GComplex.unit k).deg h q at hx
    rwa [hbot, Submodule.mem_bot] at hx
  | cons A Bs ih =>
    have hAδ : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥ := hδ A (by simp)
    have hBδ : ∀ h q : ℤ, h + q < 0 → (PlanarHom.trackTensor k Bs).deg h q = ⊥ :=
      trackTensor_deg_delta Bs (fun C hC => hδ C (by simp [hC]))
    have hABS : A.BrundanStroppelBound := hBS A (by simp)
    have hBBS : (PlanarHom.trackTensor k Bs).BrundanStroppelBound :=
      ih (fun C hC => hδ C (by simp [hC])) (fun C hC => hBS C (by simp [hC]))
    exact GComplex.BrundanStroppelBound.tensor hABS hBBS hAδ hBδ

/-- The `(0, 0)`-bidegree dimension of `PlanarHom.trackTensor k Cs` is the product of the
`(0, 0)`-bidegree dimensions of the factors. -/
theorem trackTensor_finrank_deg_zero (Cs : List (GComplex k))
    (hH : ∀ C ∈ Cs, ∀ h q : ℤ, 0 < h → C.deg h q = ⊥)
    (hδ : ∀ C ∈ Cs, ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) :
    Module.finrank k ↥((PlanarHom.trackTensor k Cs).deg 0 0) =
      (Cs.map fun (C : GComplex k) => Module.finrank k ↥(C.deg 0 0)).prod := by
  induction Cs with
  | nil =>
    change Module.finrank k ↥((GComplex.unit k).deg 0 0) = 1
    have htop : (GComplex.unit k).deg 0 0 = ⊤ := by
      change (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule k k) = ⊤
      simp
    rw [htop, finrank_top]
    exact Module.finrank_self k
  | cons A Bs ih =>
    have hAh : ∀ h q : ℤ, 0 < h → A.deg h q = ⊥ := hH A (by simp)
    have hAδ : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥ := hδ A (by simp)
    have hBh : ∀ h q : ℤ, 0 < h → (PlanarHom.trackTensor k Bs).deg h q = ⊥ :=
      trackTensor_deg_h Bs (fun C hC => hH C (by simp [hC]))
    have hBδ : ∀ h q : ℤ, h + q < 0 → (PlanarHom.trackTensor k Bs).deg h q = ⊥ :=
      trackTensor_deg_delta Bs (fun C hC => hδ C (by simp [hC]))
    have heq := (tensorDegZeroEquiv hAh hAδ hBh hBδ).finrank_eq
    change Module.finrank k ↥((A.tensor (PlanarHom.trackTensor k Bs)).deg 0 0) =
      Module.finrank k ↥(A.deg 0 0) *
        (Bs.map fun (C : GComplex k) => Module.finrank k ↥(C.deg 0 0)).prod
    rw [heq, Module.finrank_tensorProduct,
      ih (fun C hC => hH C (by simp [hC])) (fun C hC => hδ C (by simp [hC]))]

/-- Package the multi-track external-product trace together with its `PlanarHom.trackTensor`
quasi-isomorphism as an `AnnularCutModel` (X l.4115–4130). -/
def boxtimesListAnnularCutModel (Ps : List (EndoBimodule k))
    (hH : ∀ P ∈ Ps, ∀ h q : ℤ, 0 < h → (complex P.2).deg h q = ⊥)
    (hδ : ∀ P ∈ Ps, ∀ h q : ℤ, h + q < 0 → (complex P.2).deg h q = ⊥) :
    AnnularCutModel (complex (boxtimesList Ps).2) where
  C := PlanarHom.trackTensor k (Ps.map fun P => complex P.2)
  quasiIso := quasiIsomorphic_trackTensor Ps
  deg_h := trackTensor_deg_h (Ps.map fun P => complex P.2) (by
    intro C hC
    rw [List.mem_map] at hC
    obtain ⟨P, hP, rfl⟩ := hC
    exact hH P hP)
  deg_delta := trackTensor_deg_delta (Ps.map fun P => complex P.2) (by
    intro C hC
    rw [List.mem_map] at hC
    obtain ⟨P, hP, rfl⟩ := hC
    exact hδ P hP)

/-- Cohomology of the multi-track external-product trace is supported in `h ≤ 0`
(X l.4115–4130). -/
theorem boxtimesList_cohHLE (Ps : List (EndoBimodule k))
    (hH : ∀ P ∈ Ps, ∀ h q : ℤ, 0 < h → (complex P.2).deg h q = ⊥) :
    (complex (boxtimesList Ps).2).CohHLE 0 := by
  rw [(quasiIsomorphic_trackTensor Ps).cohHLE_iff 0]
  intro h q hh
  exact AnnularCutModel.Hdeg_eq_bot_of_deg
    (trackTensor_deg_h (Ps.map fun P => complex P.2) (by
      intro C hC
      rw [List.mem_map] at hC
      obtain ⟨P, hP, rfl⟩ := hC
      exact hH P hP) h q hh)

/-- Cohomology of the multi-track external-product trace is supported in `δ = h + q ≥ 0`
(X l.4115–4130). -/
theorem boxtimesList_cohGE (Ps : List (EndoBimodule k))
    (hδ : ∀ P ∈ Ps, ∀ h q : ℤ, h + q < 0 → (complex P.2).deg h q = ⊥) :
    (complex (boxtimesList Ps).2).CohGE 0 := by
  rw [(quasiIsomorphic_trackTensor Ps).cohGE_iff 0, GComplex.cohGE_iff]
  intro h q hh
  exact AnnularCutModel.Hdeg_eq_bot_of_deg
    (trackTensor_deg_delta (Ps.map fun P => complex P.2) (by
      intro C hC
      rw [List.mem_map] at hC
      obtain ⟨P, hP, rfl⟩ := hC
      exact hδ P hP) h q hh)

/-- Concentration along `δ = 0`: cohomology of `complex (boxtimesList Ps).2` vanishes for
`h + q = 0`, `h ≠ 0` whenever every factor trace is supported in `h ≤ 0` and `δ ≥ 0` and
satisfies `GComplex.BrundanStroppelBound` (X l.4115–4130). -/
theorem boxtimesList_Hdeg_eq_bot (Ps : List (EndoBimodule k))
    (hH : ∀ P ∈ Ps, ∀ h q : ℤ, 0 < h → (complex P.2).deg h q = ⊥)
    (hδ : ∀ P ∈ Ps, ∀ h q : ℤ, h + q < 0 → (complex P.2).deg h q = ⊥)
    (hBS : ∀ P ∈ Ps, (complex P.2).BrundanStroppelBound)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (complex (boxtimesList Ps).2).Hdeg h q = ⊥ :=
  (boxtimesListAnnularCutModel Ps hH hδ).Hdeg_eq_bot
    (trackTensor_brundanStroppelBound (Ps.map fun (P : EndoBimodule k) => complex P.2)
      (by
        intro C hC
        rw [List.mem_map] at hC
        obtain ⟨P, hP, rfl⟩ := hC
        exact hδ P hP)
      (by
        intro C hC
        rw [List.mem_map] at hC
        obtain ⟨P, hP, rfl⟩ := hC
        exact hBS P hP))
    hq hh

/-- Dimension of `H^{0,0}` of the multi-track external-product trace equals the product of the
`(0, 0)`-chain dimensions of the factors (X l.4115–4130). -/
theorem boxtimesList_finrank_Hdeg_zero (Ps : List (EndoBimodule k))
    (hH : ∀ P ∈ Ps, ∀ h q : ℤ, 0 < h → (complex P.2).deg h q = ⊥)
    (hδ : ∀ P ∈ Ps, ∀ h q : ℤ, h + q < 0 → (complex P.2).deg h q = ⊥) :
    Module.finrank k ↥((complex (boxtimesList Ps).2).Hdeg 0 0) =
      (Ps.map fun (P : EndoBimodule k) => Module.finrank k ↥((complex P.2).deg 0 0)).prod := by
  have h1 := (boxtimesListAnnularCutModel Ps hH hδ).finrank_Hdeg_zero
  have h2 := trackTensor_finrank_deg_zero (Ps.map fun (P : EndoBimodule k) => complex P.2)
    (by
      intro C hC
      rw [List.mem_map] at hC
      obtain ⟨P, hP, rfl⟩ := hC
      exact hH P hP)
    (by
      intro C hC
      rw [List.mem_map] at hC
      obtain ⟨P, hP, rfl⟩ := hC
      exact hδ P hP)
  rw [List.map_map] at h2
  exact h1.trans h2

end FieldTransport

end ExoticS4.Strict.Trace
