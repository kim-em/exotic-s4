/-
The gl₂ disk categories as dg categories: construct node C1 of `PLAN.md`
(paper F, l.1181-1247).
-/
module

public import ExoticS4.Lib.Gl2.GradedFibre
public import ExoticS4.Lib.Gl2.Matching

/-!
# The disk dg categories

`Arc₀.homComplex hT a b` is `Hom₀(a, b)` as a bigraded complex concentrated in homological degree
`0` with zero differential, and `Arc₀.dgCat hT` is the dg category of the graded linear category
`Arc₀ P k O`.

`exists_functorialGl2Theory` constructs the `FunctorialGl2Theory` of
`ExoticS4/Lib/Interfaces/Gl2Disk.lean`: `disk m` is the full dg subcategory of
`Arc₀.dgCat` on the noncrossing matchings of `2m` points, over the Laurent pigments with
coefficients in an algebraic closure of `k`.

Faithfulness. F l.1191-1195 defines the Hom categories as "perfect closures" of the categories of
disk webs and foams. Here `disk m` has the matching webs `z_a` as its only objects, with the
morphism spaces of Lemma F:2.2. By that lemma the `z_a` split-generate the perfect closure, so the
two have the same dg modules; the field `generate` is immediate for this model because every
object is a matching web. The actual matching-generator foam comparison, including integral
spanning and inverse dg functors, is proved in `Tangle/MatchingSpanning.lean`,
`Tangle/MatchingFibre.lean` and `Tangle/MatchingDG.lean`. Bare-circle delooping
(F l.1211-1212) is implemented in `Tangle/Local.lean`. An equivalence with a perfect closure
and the corresponding Morita theorem are not asserted here.
-/

@[expose] public section

namespace ExoticS4

open CategoryTheory TensorProduct

namespace GComplex

variable {k : Type} [CommRing k]

/-- For a complex with zero differential, the class map `V → H`. -/
def clsMap (A : GComplex k) (hd : A.d = 0) : A.V →ₗ[k] A.H :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict A.cocycles LinearMap.id fun x => by
    simp [cocycles, hd]

theorem clsMap_bijective (A : GComplex k) (hd : A.d = 0) :
    Function.Bijective (A.clsMap hd) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [clsMap, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := hx
    rw [hd] at hy
    exact hy.symm
  · intro ξ
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ ξ
    exact ⟨x, rfl⟩

theorem Hdeg_eq_map_clsMap (A : GComplex k) (hd : A.d = 0) (h q : ℤ) :
    A.Hdeg h q = (A.deg h q).map (A.clsMap hd) := by
  rw [Hdeg, clsMap, Submodule.map_comp]
  congr 1
  ext ⟨x, hx⟩
  simp [Subtype.ext_iff]

/-- For a complex with zero differential, `H^{h,q}` is the homogeneous part `deg h q`. -/
noncomputable def degEquivHdeg (A : GComplex k) (hd : A.d = 0) (h q : ℤ) :
    A.deg h q ≃ₗ[k] A.Hdeg h q :=
  (LinearEquiv.submoduleMap (LinearEquiv.ofBijective _ (A.clsMap_bijective hd)) (A.deg h q)).trans
    (LinearEquiv.ofEq _ _ (by rw [A.Hdeg_eq_map_clsMap hd]; rfl))

end GComplex

namespace DGCat

variable {k : Type} [CommRing k]

/-- The full dg subcategory of `C` on a family of objects `F : X → C.Obj`. -/
def pullback (C : DGCat k) {X : Type} (F : X → C.Obj) : DGCat k where
  Obj := X
  Hom a b := C.Hom (F a) (F b)
  comp a b c := C.comp (F a) (F b) (F c)
  id a := C.id (F a)
  id_deg a := C.id_deg (F a)
  id_closed a := C.id_closed (F a)
  id_comp a b := C.id_comp (F a) (F b)
  comp_id a b := C.comp_id (F a) (F b)
  assoc a b c e := C.assoc (F a) (F b) (F c) (F e)

/-- The set of all objects generates. -/
theorem generates_of_forall_mem (C : DGCat k) {S : Set C.Obj} (hS : ∀ c, c ∈ S) :
    C.Generates S :=
  fun _ _ _ h c => h c (hS c)

end DGCat

namespace Gl2

variable {O : Type} [Fintype O] {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R]

namespace Arc₀

variable {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- `Hom₀(a, b)` as a bigraded complex: homological degree `0`, zero differential, quantum
grading `homDeg` (F l.1193-1194: "the quantum-graded categories of disk webs and foams in
homological degree zero"). -/
noncomputable def homComplex (a b : Arc P k O) : GComplex k where
  V := (reduce P k O).obj a ⟶ (reduce P k O).obj b
  deg h q := if h = 0 then homDeg hT a b q else ⊥
  d := 0
  sgn := LinearMap.id
  isInternal := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun p => ?_) ?_
    · by_cases hp : p.1 = 0
      · simp only [if_pos hp]
        refine ((isInternal_homDeg hT a b).submodule_iSupIndep p.2).mono_right
          (iSup₂_le fun p' hp' => ?_)
        by_cases hp'0 : p'.1 = 0
        · rw [if_pos hp'0]
          exact le_iSup₂_of_le p'.2 (fun h => hp' (Prod.ext (hp'0.trans hp.symm) h)) le_rfl
        · rw [if_neg hp'0]
          exact bot_le
      · simp only [if_neg hp]
        exact disjoint_bot_left
    · rw [eq_top_iff, ← (isInternal_homDeg hT a b).submodule_iSup_eq_top]
      exact iSup_le fun q => le_iSup_of_le (0, q) (by simp)
  d_sq := by simp
  d_deg := fun h q x _ => by simp
  sgn_deg := fun h q x hx => by
    by_cases hh : h = 0
    · subst hh
      simp
    · rw [if_neg hh] at hx
      rw [(Submodule.mem_bot k).1 hx]
      simp

/-- **The dg category of Khovanov's arc category**: morphism complexes in homological degree
`0`, composition `g ⊗ f ↦ f ≫ g`. -/
noncomputable def dgCat : DGCat k where
  Obj := Arc P k O
  Hom a b := homComplex hT a b
  comp a b c :=
    { f := TensorProduct.lift
        (Linear.comp ((reduce P k O).obj a) ((reduce P k O).obj b) ((reduce P k O).obj c)).flip
      comm := by
        have hd : ((homComplex hT b c).tensor (homComplex hT a b)).d = 0 := by
          change TensorProduct.map (0 : _ →ₗ[k] _) LinearMap.id +
            TensorProduct.map LinearMap.id (0 : _ →ₗ[k] _) = 0
          rw [TensorProduct.map_zero_left, TensorProduct.map_zero_right]
          exact add_zero _
        refine LinearMap.ext fun t => ?_
        exact (congrArg _ (LinearMap.congr_fun hd t)).trans (map_zero _)
      deg_le := fun h q => GComplex.tensorDeg_le _ _ fun a' b' x y hx hy => by
        have key : TensorProduct.lift
            (Linear.comp ((reduce P k O).obj a) ((reduce P k O).obj b)
              ((reduce P k O).obj c)).flip (x ⊗ₜ[k] y) = y ≫ x := TensorProduct.lift.tmul x y
        change TensorProduct.lift
            (Linear.comp ((reduce P k O).obj a) ((reduce P k O).obj b)
              ((reduce P k O).obj c)).flip (x ⊗ₜ[k] y) ∈ (if h = 0 then homDeg hT a c q else ⊥)
        rw [key]
        change y ≫ x ∈ (if h = 0 then homDeg hT a c q else ⊥)
        change x ∈ (if a' = 0 then homDeg hT b c b' else ⊥) at hx
        change y ∈ (if h - a' = 0 then homDeg hT a b (q - b') else ⊥) at hy
        by_cases ha : a' = 0
        · by_cases hh : h - a' = 0
          · rw [if_pos ha] at hx
            rw [if_pos hh] at hy
            rw [if_pos (by omega)]
            have := comp_mem_homDeg hT a b c hy hx
            rwa [sub_add_cancel] at this
          · rw [if_neg hh] at hy
            have hy0 : (y : (reduce P k O).obj a ⟶ (reduce P k O).obj b) = 0 :=
              (Submodule.mem_bot k).1 hy
            have h0 : y ≫ x = 0 := by rw [hy0]; exact Limits.zero_comp
            rw [h0]
            exact zero_mem _
        · rw [if_neg ha] at hx
          have hx0 : (x : (reduce P k O).obj b ⟶ (reduce P k O).obj c) = 0 :=
            (Submodule.mem_bot k).1 hx
          have h0 : y ≫ x = 0 := by rw [hx0]; exact Limits.comp_zero
          rw [h0]
          exact zero_mem _ }
  id a := 𝟙 ((reduce P k O).obj a)
  id_deg a := by
    change _ ∈ (if (0 : ℤ) = 0 then homDeg hT a a 0 else ⊥)
    rw [if_pos rfl]
    exact id_mem_homDeg hT a
  id_closed a := rfl
  id_comp a b f := Category.comp_id f
  comp_id a b f := Category.id_comp f
  assoc a b c e f g h := (Category.assoc f g h).symm

theorem homComplex_Hdeg_of_ne (a b : Arc P k O) {h : ℤ} (hh : h ≠ 0) (q : ℤ) :
    (homComplex hT a b).Hdeg h q = ⊥ := by
  rw [GComplex.Hdeg_eq_map_clsMap _ rfl]
  change Submodule.map _ (if h = 0 then homDeg hT a b q else ⊥) = ⊥
  rw [if_neg hh]
  exact Submodule.map_bot _

/-- The cohomology of `homComplex` in bidegree `(0, q)` is `homDeg q`. -/
noncomputable def homDegEquivHdeg (a b : Arc P k O) (q : ℤ) :
    homDeg hT a b q ≃ₗ[k] (homComplex hT a b).Hdeg 0 q :=
  GComplex.degEquivHdeg (homComplex hT a b) rfl 0 q

end Arc₀

end Gl2

open Gl2 in
/-- **Construct node C1** (F.1, F.2): the gl₂ disk theory exists.

`disk m` is the full dg subcategory of `Arc₀.dgCat` on the noncrossing matchings of `2m` points,
for the Laurent pigments over an algebraic closure of `k`; its morphism complexes are the spaces
`Hom₀(z_a, z_b)` of Lemma F:2.2 in homological degree `0`, with zero differential. Every object
is a matching web, so `generate` holds trivially: this is a model of the perfect closure of F
l.1191-1195 up to Morita equivalence, not the category of all disk webs. -/
theorem exists_functorialGl2Theory (k : Type) [Field k] [CharZero k] :
    Nonempty (FunctorialGl2Theory k) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure k, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
  haveI : Invertible (2 : AlgebraicClosure k) := invertibleOfNonzero two_ne_zero
  haveI : Invertible (2 : LaurentPolynomial (AlgebraicClosure k)) :=
    (Invertible.map (LaurentPolynomial.C (R := AlgebraicClosure k)) 2).copy _
      (map_ofNat (LaurentPolynomial.C (R := AlgebraicClosure k)) 2).symm
  have hT : Transcendental k (Pigments.laurent i hi).teeVal :=
    Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective
  exact ⟨{
    disk := fun m => (Arc₀.dgCat (O := Matching.Evens m) hT).pullback
      fun a : Matching m => Matching.toArc _ k (Classical.choice ⟨a⟩) a
    web := fun a => a
    hom_h := fun m a b h q hh => Arc₀.homComplex_Hdeg_of_ne hT _ _ hh q
    hom_finite := fun m a b q => Module.Finite.equiv (Arc₀.homDegEquivHdeg hT _ _ q)
    hom_rank := fun m a b q =>
      (Arc₀.homDegEquivHdeg hT _ _ q).finrank_eq.symm.trans
        (Matching.finrank_homDeg_toArc a b _ k hT (Classical.choice ⟨a⟩) q)
    generate := fun m => DGCat.generates_of_forall_mem _ fun c => ⟨c, rfl⟩ }⟩

end ExoticS4
