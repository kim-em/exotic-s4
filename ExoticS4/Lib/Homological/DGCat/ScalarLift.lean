module

public import ExoticS4.Lib.Homological.DGCat.FirstPageSupport

/-!
# Extending filtered lifts from symbol generators

For F l.3019–3021 and 3039–3048, a denominator can be a polynomial in
the coefficient symbols. Compatible lifts form a subring even when two
expressions for the same scalar differ on chains.
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k R : Type} [CommRing k] [CommRing R] (X : GComplex k) [Module R X.H]

/-- Pairs of a scalar and a differential-commuting map inducing its action
on cohomology. The maps may change the internal bidegrees. -/
def scalarChainGraph : Subring (R × Module.End k X.V) where
  carrier := {u | ∃ hc : ∀ x, u.2 (X.d x) = X.d (u.2 x),
    ∀ ξ, mapTotalH u.2 hc ξ = u.1 • ξ}
  zero_mem' := by
    refine ⟨fun x => (map_zero X.d).symm, fun ξ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    change _ = (0 : R) • _
    rw [zero_smul]
    rfl
  one_mem' := by
    refine ⟨fun _ => rfl, fun ξ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    change _ = (1 : R) • _
    rw [one_smul]
    rfl
  add_mem' := by
    rintro ⟨r, f⟩ ⟨s, g⟩ ⟨hf, hr⟩ ⟨hg, hs⟩
    refine ⟨fun x => (congrArg₂ (· + ·) (hf x) (hg x)).trans (map_add X.d _ _).symm, fun ξ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    change _ = (r + s) • _
    rw [add_smul, ← hr, ← hs]
    rfl
  neg_mem' := by
    rintro ⟨r, f⟩ ⟨hf, hr⟩
    refine ⟨fun x => (congrArg Neg.neg (hf x)).trans (map_neg X.d _).symm, fun ξ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    change _ = (-r) • _
    rw [neg_smul, ← hr]
    rfl
  mul_mem' := by
    rintro ⟨r, f⟩ ⟨s, g⟩ ⟨hf, hr⟩ ⟨hg, hs⟩
    refine ⟨fun x => (congrArg f (hg x)).trans (hf (g x)), fun ξ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    change _ = (r * s) • _
    rw [mul_smul, ← hr, ← hs]
    rfl

end ExoticS4.GComplex

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- The endomorphisms preserving the finite bar-length pieces. -/
def lengthEnd : Subring (Module.End k (barTensor M L).V) where
  carrier := {f | PreservesLengthLinear M L f}
  zero_mem' := fun n _ _ => (barLength M L n).zero_mem
  one_mem' := fun _ _ hx => hx
  add_mem' := fun hf hg n x hx => (barLength M L n).add_mem (hf n x hx) (hg n x hx)
  neg_mem' := fun hf n x hx => (barLength M L n).neg_mem (hf n x hx)
  mul_mem' := fun hf hg n x hx => hf n _ (hg n x hx)

/-- Taking the leading length component is multiplicative for filtered
endomorphisms. -/
noncomputable def lengthEndTop (n : ℕ) :
    lengthEnd M L →+* Module.End k (barLayer M L n).V where
  toFun f := barTopLinear M L f.val n
  map_one' := LinearMap.ext fun x => barLayerProj_incl M L n x
  map_zero' := LinearMap.ext fun _ => map_zero (barLayerProj M L n)
  map_add' _ _ := LinearMap.ext fun _ => map_add (barLayerProj M L n) _ _
  map_mul' f g := LinearMap.ext fun x => barLayerProj_mapLinear M L f.val f.property n
    (g.property n _ (barLayerIncl_mem_length M L le_rfl x))

variable (R : Type) [CommRing R] [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]

/-- Exterior scalars admitting one filtered chain map inducing the given
actions on total cohomology and on every first length page. -/
noncomputable def liftableScalars : Subring R :=
  ((GComplex.scalarChainGraph (R := R) (barTensor M L)).comap
       ((RingHom.id R).prodMap (lengthEnd M L).subtype) ⊓
     ⨅ n, (GComplex.scalarChainGraph (R := R) (barLayer M L n)).comap
       ((RingHom.id R).prodMap (lengthEndTop M L n))).map (RingHom.fst R _)

/-- Membership records the precise filtered-lift equations required by
the first-page support descent (F l.3019–3021). -/
theorem mem_liftableScalars_iff (r : R) :
    r ∈ liftableScalars M L R ↔
      ∃ (f : Module.End k (barTensor M L).V) (hf : PreservesLengthLinear M L f)
        (hc : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x)),
        (∀ ξ, GComplex.mapTotalH f hc ξ = r • ξ) ∧
        ∀ n ξ, barPageOneMap M L f hf hc n ξ = r • ξ := by
  constructor
  · rintro ⟨⟨s, f⟩, ⟨⟨hc, ht⟩, h⟩, rfl⟩
    refine ⟨f.val, f.property, hc, ht, fun n => ?_⟩
    obtain ⟨_, hz⟩ := (Subring.mem_iInf.mp h n)
    exact hz
  · rintro ⟨f, hf, hc, ht, hp⟩
    refine ⟨⟨r, ⟨f, hf⟩⟩, ⟨⟨hc, ht⟩, Subring.mem_iInf.mpr fun n => ?_⟩, rfl⟩
    exact ⟨barTopLinear_d M L f hf hc n, hp n⟩

variable [Algebra k R] [IsScalarTower k R (barTensor M L).H]
  [∀ n, IsScalarTower k R (barLayer M L n).H]

/-- Ground scalars have their usual chain lift in every length. -/
theorem algebraMap_mem_liftableScalars (c : k) : algebraMap k R c ∈ liftableScalars M L R := by
  let f : Module.End k (barTensor M L).V := c • LinearMap.id
  have hf : PreservesLengthLinear M L f := fun n _ hx => (barLength M L n).smul_mem c hx
  have hc : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x) :=
    fun x => (map_smul (barTensor M L).d c x).symm
  refine (mem_liftableScalars_iff M L R _).mpr ⟨f, hf, hc, ?_, ?_⟩
  · intro ξ
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    rw [algebraMap_smul]
    rfl
  · intro n ξ
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    rw [algebraMap_smul]
    have eq : barTopLinear M L f n x = c • x :=
      (map_smul (barLayerProj M L n) c (barLayerIncl M L n x)).trans
        (congrArg (c • ·) (barLayerProj_incl M L n x))
    exact GComplex.cls_congr _ _ _ eq

/-- It suffices to realize the generators of the exterior algebra by chain
lifts, with the ground-ring actions supplied by the scalar towers. -/
theorem all_liftableScalars_of_adjoin (s : Set R) (generate : Algebra.adjoin k s = ⊤)
    (hs : s ⊆ liftableScalars M L R) (r : R) : r ∈ liftableScalars M L R := by
  let B : Subalgebra k R :=
    { (liftableScalars M L R).toSubsemiring with
      algebraMap_mem' := algebraMap_mem_liftableScalars M L R }
  have hb : Algebra.adjoin k s ≤ B := Algebra.adjoin_le hs
  rw [generate] at hb
  exact hb (Algebra.mem_top : r ∈ (⊤ : Subalgebra k R))

end ExoticS4.DGCat
