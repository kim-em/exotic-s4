/-
Graded quotients of bigraded complexes, for normalized bars (F l.214-217).
-/
module

public import ExoticS4.Lib.Homological.Subcomplex

/-!
# Quotients by graded subcomplexes

The quotient keeps the internal direct-sum bigrading. Invariance under the
homogeneous projections is essential: invariance under differential and parity
alone would not suffice over a general coefficient ring.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.GComplex.Subcomplex
variable {k : Type} [CommRing k] {A : GComplex k} (S : Subcomplex A)

/-- The homogeneous projection induced on the quotient. -/
def quotientProj (p : ℤ × ℤ) : A.V ⧸ S.carrier →ₗ[k] A.V ⧸ S.carrier :=
  S.carrier.mapQ S.carrier (A.proj p) (S.proj_mem p)

/-- A homogeneous lift has the same projection after passing to the quotient. -/
theorem quotientProj_of_mem (p : ℤ × ℤ) {x : A.V} (hx : x ∈ A.deg p.1 p.2) :
    S.quotientProj p (S.carrier.mkQ x) = S.carrier.mkQ x :=
  congrArg S.carrier.mkQ (A.proj_of_mem p hx)

/-- The quotient grading is still an internal direct sum. -/
theorem quotient_isInternal : DirectSum.IsInternal
    (fun p : ℤ × ℤ => (A.deg p.1 p.2).map S.carrier.mkQ) := by
  classical
  refine isInternal_of_proj _ (fun _ : ℤ × ℤ => A.V ⧸ S.carrier) id
    S.quotientProj ?_ ?_ ?_
  · rw [← Submodule.map_iSup, A.iSup_deg, Submodule.map_top,
      LinearMap.range_eq_top.2 S.carrier.mkQ_surjective]
  · exact fun i j h x ⟨y, hy, he⟩ => he ▸
      (congrArg S.carrier.mkQ (A.proj_of_mem_ne (Ne.symm h) hy)).trans (map_zero _)
  · refine S.carrier.mkQ_surjective.forall.2 ?_
    exact fun x hx => (Submodule.Quotient.mk_eq_zero S.carrier).2
      (let ⟨s, hs⟩ := A.exists_sum_proj x
       hs ▸ S.carrier.sum_mem (fun p _ =>
         (Submodule.Quotient.mk_eq_zero S.carrier).1 (hx p)))

/-- The bigraded quotient complex, over an arbitrary commutative ring. -/
def quotient : GComplex k where
  V := A.V ⧸ S.carrier
  deg h q := (A.deg h q).map S.carrier.mkQ
  d := S.carrier.mapQ S.carrier A.d S.d_mem
  sgn := S.carrier.mapQ S.carrier A.sgn S.sgn_mem
  isInternal := S.quotient_isInternal
  d_sq := LinearMap.ext (S.carrier.mkQ_surjective.forall.2 fun x =>
    (congrArg S.carrier.mkQ (A.d_d x)).trans (map_zero _))
  d_deg h q _ hx := let ⟨y, hy, he⟩ := hx
    he ▸ Submodule.mem_map_of_mem (A.d_deg h q y hy)
  sgn_deg h q _ hx := let ⟨y, hy, he⟩ := hx
    he ▸ (congrArg S.carrier.mkQ (A.sgn_deg h q y hy)).trans (map_zsmul _ _ _)

/-- Projection to a graded quotient is a degree-preserving chain map. -/
def quotientMap : Hom A S.quotient where
  f := S.carrier.mkQ
  comm := rfl
  deg_le _ _ _ hx := Submodule.mem_map_of_mem hx

end ExoticS4.GComplex.Subcomplex
