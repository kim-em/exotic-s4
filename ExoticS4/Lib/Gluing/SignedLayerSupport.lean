module

public import ExoticS4.Lib.Gluing.SweepBarAction
public import ExoticS4.Lib.Homological.DGCat.GradedLiftSupport

/-!
# Signed cap coefficients on the first length page

For the strict retained ends, Künneth reduces the scalar comparison on the
whole first page to closed cap and tail tensors (F l.3017–3021).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- The first-page class of one closed cap followed by a closed bar tail. -/
def closedLayerWord (s : ℕ) (d : C.Obj) (u : (M.obj d).V) (hu : (M.obj d).d u = 0)
    (t : (barT L s d).V) (ht : (barT L s d).d t = 0) : (barLayer M L s).H :=
  (barLayer M L s).cls (layerGen M (barT L s) d u t) (by
    change (layerW M (barT L s)).d _ = 0
    simp only [layerW_d_gen, hu, ht, map_zero, LinearMap.zero_apply, zero_add])

/-- The field Künneth map detects equality with a scalar action on closed
cap/tail generators in the actual bar layer. -/
theorem eq_smul_of_closedLayerWord (s : ℕ) {R : Type} [CommRing R] [Algebra k R]
    [Module R (barLayer M L s).H] [IsScalarTower k R (barLayer M L s).H] (r : R)
    (f : Module.End k (barLayer M L s).H)
    (h : ∀ d u hu t ht, f (closedLayerWord M L s d u hu t ht) =
      r • closedLayerWord M L s d u hu t ht) (ξ : (barLayer M L s).H) : f ξ = r • ξ := by
  let g : Module.End k (barLayer M L s).H :=
    { toFun := (r • ·)
      map_add' := smul_add r
      map_smul' := fun c x => by
        change r • (c • x) = c • (r • x)
        rw [← algebraMap_smul R c x, ← algebraMap_smul R c (r • x), smul_comm] }
  let e := barLayerCohomology M L s
  have he : f.comp e.toLinearMap = g.comp e.toLinearMap := by
    apply layerW_ext
    intro d μ z
    obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls μ
    obtain ⟨t, ht, hz⟩ := GComplex.exists_cls (barTCohomology L s d z)
    have hz' : z = (barTCohomology L s d).symm ((barT L s d).cls t ht) := by
      rw [hz, LinearEquiv.symm_apply_apply]
    rw [hz']
    change f (barLayerCohomology M L s _) = r • barLayerCohomology M L s _
    rw [barLayerCohomology_gen M L s d u hu t ht]
    exact h d u hu t ht
  obtain ⟨y, rfl⟩ := e.surjective ξ
  exact LinearMap.congr_fun he y

end ExoticS4.DGCat

namespace ExoticS4.SignedSweepReading

open DGCat Strict

variable {k : Type} [Field k] {E C F : DGCat k} (P : Bimodule E C) (Q : Bimodule C F)
  (a : E.Obj) (b : F.Obj)

local notation "M" => Q.right b
local notation "Ncap" => P.left a
local notation "B" => barTensor (M) (Ncap)

private theorem exists_cls_of_eq {X : GComplex k} {x y : X.V} {hx : X.d x = 0} (e : x = y) :
    ∃ hy : X.d y = 0, X.cls x hx = X.cls y hy :=
  ⟨e ▸ hx, GComplex.cls_congr X _ _ e⟩

/-- At the target end the signed coefficient acts only on the closed cap in
a first-page word. The displayed chain is itself closed. -/
theorem liftLeft_closedLayerWord (T : SignedSweepReading (F.Hom b b)) (n : ℤ)
    (s : ℕ) (d : C.Obj) (u : ((M).obj d).V) (hu : ((M).obj d).d u = 0)
    (t : (barT (Ncap) s d).V) (ht : (barT (Ncap) s d).d t = 0) :
    let y := layerGen (M) (barT (Ncap) s) d ((Q.left d).actL b b (T.chainCoeff n) u) t
    ∃ hy : (barLayer (M) (Ncap) s).d y = 0,
      barPageOneMap (M) (Ncap) (T.liftLeft P Q a b n) (T.liftLeft_preservesLength P Q a b n)
          (T.liftLeft_comm P Q a b n) s (closedLayerWord (M) (Ncap) s d u hu t ht) =
        (barLayer (M) (Ncap) s).cls y hy := by
  dsimp only
  apply exists_cls_of_eq
  exact (LinearMap.congr_fun (T.liftLeft_top P Q a b n s) _).trans
    (mapFirstLayerW_gen (fun d => (Q.left d).actL b b (T.chainCoeff n)) (barT (Ncap) s) d u t)

/-- The source coefficient leaves the first cap unchanged and acts on the
tail by the even map induced from its negative-cap insertion. -/
theorem liftRight_closedLayerWord (T : SignedSweepReading (E.Hom a a)) (n : ℤ)
    (s : ℕ) (d : C.Obj) (u : ((M).obj d).V) (hu : ((M).obj d).d u = 0)
    (t : (barT (Ncap) s d).V) (ht : (barT (Ncap) s d).d t = 0) :
    let y := layerGen (M) (barT (Ncap) s) d u
      (mapT false (L := Ncap) (L' := Ncap) (fun d => ((P.right d).actR a a).flip (T.chainCoeff n))
        s d t)
    ∃ hy : (barLayer (M) (Ncap) s).d y = 0,
      barPageOneMap (M) (Ncap) (T.liftRight P Q a b n) (T.liftRight_preservesLength P Q a b n)
          (T.liftRight_comm P Q a b n) s (closedLayerWord (M) (Ncap) s d u hu t ht) =
        (barLayer (M) (Ncap) s).cls y hy := by
  dsimp only
  let g d := ((P.right d).actR a a).flip (T.chainCoeff n)
  apply exists_cls_of_eq
  exact (LinearMap.congr_fun (T.liftRight_top P Q a b n s) _).trans
    (mapLayerW_gen false (M) (mapT false (L := Ncap) (L' := Ncap) g s) d u t)

variable {R : Type} [CommRing R] [Module R (barTensor (Q.right b) (P.left a)).H]
  [∀ s, Module R (barLayer (Q.right b) (P.left a) s).H]

/-- Identify an exterior scalar with the target coefficient on total cohomology
and on closed cap/tail words in each length. -/
def IsLeftScalar (T : SignedSweepReading (F.Hom b b)) (n : ℤ) (r : R) : Prop :=
  (∀ ξ : (B).H, (P.barActLHom Q a b b).mapH₂ (T.coeff n) ξ = r • ξ) ∧
  ∀ s d u hu t ht,
    let y := layerGen (M) (barT (Ncap) s) d ((Q.left d).actL b b (T.chainCoeff n) u) t
    ∀ hy, (barLayer (M) (Ncap) s).cls y hy = r • closedLayerWord (M) (Ncap) s d u hu t ht

/-- Identify an exterior scalar with the source coefficient on total cohomology
and on the closed words with the insertion in the negative cap. -/
def IsRightScalar (T : SignedSweepReading (E.Hom a a)) (n : ℤ) (r : R) : Prop :=
  (∀ ξ : (B).H, (P.barActRHom (M) a a).mapH₂ ξ (T.coeff n) = r • ξ) ∧
  ∀ s d u hu t ht,
    let y := layerGen (M) (barT (Ncap) s) d u
      (mapT false (L := Ncap) (L' := Ncap) (fun d => ((P.right d).actR a a).flip (T.chainCoeff n))
        s d t)
    ∀ hy, (barLayer (M) (Ncap) s).cls y hy = r • closedLayerWord (M) (Ncap) s d u hu t ht

/-- A generator of the exterior scalar action is identified with a signed
coefficient at either retained cap. -/
def IsSignedScalar (r : R) : Prop :=
  (∃ (T : SignedSweepReading (F.Hom b b)) (n : ℤ), T.IsLeftScalar P Q a b n r) ∨
    ∃ (T : SignedSweepReading (E.Hom a a)) (n : ℤ), T.IsRightScalar P Q a b n r

variable [Algebra k R] [∀ s, IsScalarTower k R (barLayer (Q.right b) (P.left a) s).H]

/-- The signed target insertion realizes the scalar on every first-page class. -/
theorem mem_liftableScalars_left (T : SignedSweepReading (F.Hom b b)) (n : ℤ) (r : R)
    (h : T.IsLeftScalar P Q a b n r) : r ∈ liftableScalars (M) (Ncap) R := by
  refine (mem_liftableScalars_iff (M) (Ncap) R r).mpr ⟨T.liftLeft P Q a b n,
    T.liftLeft_preservesLength P Q a b n, T.liftLeft_comm P Q a b n,
    fun ξ => (T.liftLeft_mapH P Q a b n ξ).trans (h.1 ξ), fun s => ?_⟩
  apply eq_smul_of_closedLayerWord
  intro d u hu t ht
  obtain ⟨hy, eq⟩ := T.liftLeft_closedLayerWord P Q a b n s d u hu t ht
  exact eq.trans (h.2 s d u hu t ht hy)

/-- The signed source insertion realizes the scalar on every first-page class. -/
theorem mem_liftableScalars_right (T : SignedSweepReading (E.Hom a a)) (n : ℤ) (r : R)
    (h : T.IsRightScalar P Q a b n r) : r ∈ liftableScalars (M) (Ncap) R := by
  refine (mem_liftableScalars_iff (M) (Ncap) R r).mpr ⟨T.liftRight P Q a b n,
    T.liftRight_preservesLength P Q a b n, T.liftRight_comm P Q a b n,
    fun ξ => (T.liftRight_mapH P Q a b n ξ).trans (h.1 ξ), fun s => ?_⟩
  apply eq_smul_of_closedLayerWord
  intro d u hu t ht
  obtain ⟨hy, eq⟩ := T.liftRight_closedLayerWord P Q a b n s d u hu t ht
  exact eq.trans (h.2 s d u hu t ht hy)

/-- If the exterior algebra is generated by the identified signed coefficients,
every scalar has a compatible lift on chains. -/
theorem all_liftableScalars_of_signed [IsScalarTower k R (B).H]
    (s : Set R) (generate : Algebra.adjoin k s = ⊤)
    (read : ∀ r ∈ s, IsSignedScalar P Q a b r)
    (r : R) : r ∈ liftableScalars (M) (Ncap) R := by
  apply all_liftableScalars_of_adjoin (M) (Ncap) R s generate _ r
  intro z hz
  rcases read z hz with ⟨T, n, h⟩ | ⟨T, n, h⟩
  · exact T.mem_liftableScalars_left P Q a b n z h
  · exact T.mem_liftableScalars_right P Q a b n z h

/-- With the face-cycle scalar comparison, a prime supporting the strict
pairing supports the graded cap pairing and some first length page. The
fractions used in the support test are covered by generation of the specified
algebra of exterior scalars. -/
theorem supports_of_signed_generators [IsScalarTower k R (B).H]
    [Module R (barTensor (M).cohomology (Ncap).cohomology).H]
    [IsScalarTower k R (barTensor (M).cohomology (Ncap).cohomology).H]
    (s : Set R) (generate : Algebra.adjoin k s = ⊤)
    (read : ∀ r ∈ s, IsSignedScalar P Q a b r)
    (graded : ∀ r ∈ s, GradedCycleScalar (M) (Ncap) r)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R (B).H) :
    (∃ n, p ∈ Module.support R (barLayer (M) (Ncap) n).H) ∧
      p ∈ Module.support R (barTensor (M).cohomology (Ncap).cohomology).H := by
  have lifts := all_liftableScalars_of_signed P Q a b s generate read
  exact firstPage_and_gradedPairing_of_liftableScalars (M) (Ncap) lifts
    (gradedCycleScalar_of_adjoin (M) (Ncap) s generate lifts graded) p hp

end ExoticS4.SignedSweepReading
