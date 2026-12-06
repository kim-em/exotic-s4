module

public import ExoticS4.Lib.Gluing.WidthCofiberSupport
public import ExoticS4.Lib.Gluing.SignedLayerSupport

/-!
# The signed end difference on the smaller-width bar

In X l.2238–2242 the test on the induced term is made on strings. A relation
holding at all first-layer support primes acts locally nilpotently on the
whole induced term, using the signed exterior lifts of F l.3020–3021.
-/

@[expose] public section

namespace ExoticS4.SignedSweepReading

open DGCat Strict GComplex

variable {k : Type} [Field k] {E C D : DGCat k} (P : Bimodule E C) (Q : Bimodule C D)
  {a : E.Obj} {b : D.Obj}
  (s : SignedSweepReading (E.Hom a a)) (t : SignedSweepReading (D.Hom b b))

local notation "M" => Q.right b
local notation "L" => P.left a
local notation "B" => barTensor (M) (L)

/-- Reading the end difference on the derived tensor amounts to subtracting
the two signed cap insertions on total cohomology (X l.2238–2242). -/
theorem endDifferenceH_tensor (n : ℤ) (z : (B).H) :
    endDifferenceH s t (P.tensor Q) n z =
      mapTotalH (t.liftLeft P Q a b n) (t.liftLeft_comm P Q a b n) z -
      mapTotalH (s.liftRight P Q a b n) (s.liftRight_comm P Q a b n) z := by
  obtain ⟨x, hx, rfl⟩ := exists_cls z
  let l := t.liftLeft P Q a b n
  let r := s.liftRight P Q a b n
  have hl := map_closed_of_comm l (t.liftLeft_comm P Q a b n) hx
  have hr := map_closed_of_comm r (s.liftRight_comm P Q a b n) hx
  exact (cls_congr (B) _ _ (congrArg₂ (fun u v : (B).V => u - v)
    (Bimodule.BarReassociate.tensor_actL P Q a b b (t.chainCoeff n) x)
    (Bimodule.BarReassociate.tensor_actR P Q a a b x (s.chainCoeff n)))).trans
    ((Submodule.mkQ ((B).coboundaries.comap (B).cocycles.subtype)).map_sub ⟨l x, hl⟩ ⟨r x, hr⟩)

/-- With signed generators for the exterior scalars, a relation at all
support primes of the length layers kills each class in the smaller bar by
a class-dependent power. This supplies the bar hypothesis of
`mem_prime_widthCofiber_of_endDifference` (X l.2238–2242). -/
theorem endDifferenceH_tensor_locallyNilpotent_of_layers (n : ℤ)
    {R : Type} [CommRing R] [Algebra k R] [Module R (B).H] [IsScalarTower k R (B).H]
    [∀ m, Module R (barLayer (M) (L) m).H] [∀ m, IsScalarTower k R (barLayer (M) (L) m).H]
    (gens : Set R) (generate : Algebra.adjoin k gens = ⊤)
    (read : ∀ r ∈ gens, IsSignedScalar P Q a b r)
    (u v : R) (hu : t.IsLeftScalar P Q a b n u) (hv : s.IsRightScalar P Q a b n v)
    (layers : ∀ m (p : PrimeSpectrum R), p ∈ Module.support R (barLayer (M) (L) m).H →
      u - v ∈ p.asIdeal) (z : (B).H) :
    ∃ j : ℕ, (endDifferenceH s t (P.tensor Q) n)^[j] z = 0 := by
  have lifts := all_liftableScalars_of_signed P Q a b gens generate read
  choose f len comm total page using fun r => (mem_liftableScalars_iff (M) (L) R r).mp (lifts r)
  have hmem (p : PrimeSpectrum R) (hp : p ∈ Module.support R (B).H) : u - v ∈ p.asIdeal :=
    let ⟨m, hm⟩ := exists_firstPage_of_mem_bar_support (M) (L) p hp f len comm total page
    layers m p hm
  obtain ⟨j, hj⟩ := (locallyNilpotent_iff_forall_mem_support.mpr hmem) z
  have eq : ⇑(endDifferenceH s t (P.tensor Q) n) = fun x : (B).H => (u - v) • x :=
    funext fun (x : (B).H) => (endDifferenceH_tensor P Q s t n x).trans
      ((congrArg₂ (fun u v : (B).H => u - v) ((t.liftLeft_mapH P Q a b n x).trans (hu.1 x))
        ((s.liftRight_mapH P Q a b n x).trans (hv.1 x))).trans (sub_smul u v x).symm)
  exact ⟨j, ((congrArg (fun f => f^[j] z) eq).trans (smul_iterate_apply (u - v) j z)).trans hj⟩

end ExoticS4.SignedSweepReading
