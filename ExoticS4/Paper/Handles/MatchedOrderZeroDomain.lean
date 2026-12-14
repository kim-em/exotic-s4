module

public import ExoticS4.Paper.Handles.MatchedSurface
public import ExoticS4.Paper.Handles.MatchedOrderZeroMaps

/-!
# The order-zero domain on the signed matching branch

The four polygon coordinates and the repeated traces are determined by the signed
surface coordinates. The other two affine coordinates are the two frames. Maps
between the existing order-zero ring and the corresponding localization carry
every ordinary denominator by this substitution (X 6113–6146).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open ExoticS4.Characters

variable {k : Type} [Field k] [CharZero k]

/-- The nine handle coordinates and four polygon coordinates of a signed
trace tuple with two frames (X l.6124–6139). -/
def signedAffineCoordinates {R : Type} [CommRing R] (t : SignedHandleTraces R)
    (r s : R) : Coordinate → R
  | .inl .a03 => t.x
  | .inl .b03 => t.y
  | .inl .a12 => t.X
  | .inl .b12 => t.Y
  | .inl .a45 => t.X
  | .inl .b45 => t.x
  | .inl .ab45 => t.z
  | .inl .frame03 => r
  | .inl .frame12 => s
  | .inr j => ![t.x, t.y, t.X, t.Y] j ^ 2

section Equations

variable {R : Type} [CommRing R] [Algebra k R] (a : ActiveData k)
  (t : SignedHandleTraces R) (r s : R)

private theorem eval_signedEquation (ht : let p := a.map (algebraMap k R)
    IsMatched p.c03 p.h03 p.c12 p.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x)) (i : Fin 9) :
    MvPolynomial.aeval (signedAffineCoordinates t r s) (signedEquation a i) = 0 := by
  let f : MvPolynomial Coordinate k →ₐ[k] R := MvPolynomial.aeval (signedAffineCoordinates t r s)
  have hL : f (longitude03 a) = t.x := by
    change MvPolynomial.aeval (signedAffineCoordinates t r s) (longitude03 a) = _
    simp only [longitudeCommutator, handle, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      map_mul, map_add, map_sub, map_pow, map_ofNat, signedAffineCoordinates]
    have h := ht.first
    dsimp only [ActiveData.map] at h
    linear_combination -h
  have hM : f (longitude12 a) = t.y := by
    change MvPolynomial.aeval (signedAffineCoordinates t r s) (longitude12 a) = _
    simp only [longitudeCommutator, handle, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      map_mul, map_add, map_sub, map_pow, map_ofNat, signedAffineCoordinates]
    have h := ht.second
    dsimp only [ActiveData.map] at h
    linear_combination -h
  have hW : f commutator45 = t.Y := by
    change MvPolynomial.aeval (signedAffineCoordinates t r s) commutator45 = _
    simp only [freeCommutator, handle, MvPolynomial.aeval_X, map_mul, map_add, map_sub, map_pow,
      map_ofNat, signedAffineCoordinates]
    have hu : IsUnit (4 : R) := by
      simpa only [map_ofNat] using
        (isUnit_iff_ne_zero.mpr (by norm_num : (4 : k) ≠ 0)).map (algebraMap k R)
    apply hu.mul_left_cancel
    linear_combination ht.third
  change f (signedEquation a i) = 0
  refine Fin.addCases (m := 4) (n := 5) (fun j => ?_) (fun j => ?_) i
  · rw [signedEquation_polygon]
    fin_cases j <;> simp [f, equation, pivotRow, squaredReading, signedReading,
      matchPolygon, polygon, handle, signedAffineCoordinates]
  · rw [signedEquation_branch]
    fin_cases j <;> simp [f, map_sub, hL, hM, hW, handle, signedAffineCoordinates]
end Equations

private abbrev OS (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :=
  OrderZeroRing a (signedTests a tests)

private def quotientTraces (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    SignedHandleTraces (OS a tests) :=
  let f := orderZeroMap a (signedTests a tests)
  ⟨f (handle .a03), f (handle .b03), f (handle .a12), f (handle .b12), f (handle .ab45)⟩

omit [CharZero k] in
private theorem quotient_branch_equations (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (i : Fin 5) :
    let f := orderZeroMap a (signedTests a tests)
    f (![commutator45 - handle .b12, handle .a45 - handle .a12, handle .b45 - handle .a03,
        longitude12 a - handle .b03, longitude03 a - handle .a03] i) = 0 := by
  have h := ambientToOrderZero_signedEquation a tests (Fin.natAdd 4 i)
  rw [signedEquation_branch] at h
  exact h

omit [CharZero k] in
omit [CharZero k] in
private theorem quotientTraces_isMatched (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    let p := a.map (algebraMap k (OS a tests))
    let t := quotientTraces a tests
    IsMatched p.c03 p.h03 p.c12 p.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x) := by
  let f := orderZeroMap a (signedTests a tests)
  have hL : f (longitude03 a) = f (handle .a03) :=
    sub_eq_zero.mp (by simpa only [Matrix.cons_val_four, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.tail_cons, map_sub] using
      quotient_branch_equations a tests 4)
  have hM : f (longitude12 a) = f (handle .b03) :=
    sub_eq_zero.mp (by simpa only [Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.tail_cons, map_sub] using
      quotient_branch_equations a tests 3)
  have hW : f commutator45 = f (handle .b12) :=
    sub_eq_zero.mp (by simpa only [Matrix.cons_val_zero, map_sub] using
      quotient_branch_equations a tests 0)
  have hu : f (handle .a45) = f (handle .a12) :=
    sub_eq_zero.mp (by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.tail_cons, map_sub] using
      quotient_branch_equations a tests 1)
  have hv : f (handle .b45) = f (handle .a03) :=
    sub_eq_zero.mp (by simpa only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_sub]
      using quotient_branch_equations a tests 2)
  simp only [longitudeCommutator, freeCommutator, map_add, map_sub, map_mul, map_pow, map_ofNat,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hu, hv] at hL hM hW
  dsimp only [ActiveData.map, quotientTraces]
  exact ⟨by linear_combination -hL, by linear_combination -hM, by linear_combination 4 * hW⟩

/-- The matching surface with the two frame variables adjoined (X l.6132–6139). -/
abbrev FramedSurface (a : ActiveData k) := MvPolynomial (Fin 2) (SignedSurface a)

private def surfacePolynomialMap (a : ActiveData k) :
    MvPolynomial Coordinate k →ₐ[k] FramedSurface a :=
  let t := signedSurfaceTraces a
  let f : SignedSurface a →+* FramedSurface a := MvPolynomial.C
  MvPolynomial.aeval (signedAffineCoordinates ⟨f t.x, f t.y, f t.X, f t.Y, f t.z⟩
    (MvPolynomial.X 0) (MvPolynomial.X 1))

/-- The ordinary test polynomials restricted to the framed signed surface
(X l.6138–6143). -/
@[no_expose] def surfaceDenominators (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Submonoid (FramedSurface a) :=
  Submonoid.closure (surfacePolynomialMap a '' ordinary (signedTests a tests))

set_option maxHeartbeats 4000000 in
-- Extensionality checks compare the nested monic quotients and localizations.
/-- The signed order-zero quotient is the framed matching surface with its ordinary
tests inverted (X l.6113–6146). -/
@[no_expose] def orderZeroLocalizationEquiv (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (h : a.h03 ≠ 0) (H : a.h12 ≠ 0) :
    OrderZeroRing a (signedTests a tests) ≃ₐ[k] Localization (surfaceDenominators a tests) := by
  let S := OS a tests
  let σ := orderZeroMap a (signedTests a tests)
  let M := surfaceDenominators a tests
  let L := Localization M
  let t := quotientTraces a tests
  let α := signedSurfaceLift a t h H (quotientTraces_isMatched a tests)
  let β : FramedSurface a →ₐ[k] S := MvPolynomial.aevalTower α
    ![σ (handle .frame03), σ (handle .frame12)]
  obtain ⟨hx, hy, hX, hY, hz⟩ := signedSurfaceLift_traces a t h H (quotientTraces_isMatched a tests)
  change α (signedSurfaceTraces a).x = t.x at hx
  change α (signedSurfaceTraces a).y = t.y at hy
  change α (signedSurfaceTraces a).X = t.X at hX
  change α (signedSurfaceTraces a).Y = t.Y at hY
  change α (signedSurfaceTraces a).z = t.z at hz
  have hcomp : β.comp (surfacePolynomialMap a) = σ := by
    ext c : 1
    rcases c with c | j
    · cases c
      all_goals simp only [AlgHom.comp_apply, surfacePolynomialMap, MvPolynomial.aeval_X,
        signedAffineCoordinates, β, MvPolynomial.aevalTower_C, MvPolynomial.aevalTower_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, hX, hY, hz, t, quotientTraces, handle]
      all_goals simp only [σ]
      · exact (sub_eq_zero.mp (by
          simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons,
            map_sub, handle] using
          quotient_branch_equations a tests 1)).symm
      · exact (sub_eq_zero.mp (by
          simpa only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_sub,
            handle] using quotient_branch_equations a tests 2)).symm
    · have hP (i : Fin 9) : σ (equation a i) = 0 :=
        ambientToOrderZero_equation a (signedTests a tests) i
      fin_cases j
      · have he := hP 0
        simpa [β, surfacePolynomialMap, signedAffineCoordinates, hx, t, quotientTraces, handle,
          equation, squaredReading, signedReading, matchPolygon, polygon] using sub_eq_zero.mp
            (show σ (handle .a03) ^ 2 - σ (polygon 0) = 0 by
              simpa [equation, squaredReading, signedReading, matchPolygon] using he)
      · have he := hP 1
        simpa [β, surfacePolynomialMap, signedAffineCoordinates, hy, t, quotientTraces, handle,
          polygon] using sub_eq_zero.mp
            (show σ (handle .b03) ^ 2 - σ (polygon 1) = 0 by
              simpa [equation, squaredReading, signedReading, matchPolygon] using he)
      · have he := hP 3
        simpa [β, surfacePolynomialMap, signedAffineCoordinates, hX, t, quotientTraces, handle,
          polygon] using sub_eq_zero.mp
            (show σ (handle .a12) ^ 2 - σ (polygon 2) = 0 by
              simpa [equation, squaredReading, signedReading, matchPolygon] using he)
      · have he := hP 4
        simpa [β, surfacePolynomialMap, signedAffineCoordinates, hY, t, quotientTraces, handle,
          polygon] using sub_eq_zero.mp
            (show σ (handle .b12) ^ 2 - σ (polygon 3) = 0 by
              simpa [equation, squaredReading, signedReading, matchPolygon] using he)
  have hunit (d : M) : IsUnit (β d.val) := by
    rcases d with ⟨d, hd⟩
    change IsUnit (β d)
    induction hd using Submonoid.closure_induction with
    | mem d hd =>
      obtain ⟨p, hp, rfl⟩ := hd
      have hβ : β (surfacePolynomialMap a p) = σ p := AlgHom.congr_fun hcomp p
      rw [hβ]
      exact orderZeroMap_isUnit a (signedTests a tests) ⟨p, hp⟩
    | one => simpa only [map_one] using (isUnit_one (M := S))
    | mul p q _ _ hp hq => simpa only [map_mul] using hp.mul hq
  let g : L →ₐ[k] S := IsLocalization.liftAlgHom (A := k) (R := FramedSurface a)
    (M := M) (S := L) (P := S) (f := β) hunit
  let loc : FramedSurface a →ₐ[k] L := IsScalarTower.toAlgHom _ _ _
  let f := loc.comp (surfacePolynomialMap a)
  have hf (d : ordinary (signedTests a tests)) : IsUnit (f d.val) := by
    have hd : surfacePolynomialMap a d.val ∈ M :=
      Submonoid.subset_closure (Set.mem_image_of_mem _ d.property)
    exact IsLocalization.map_units (M := M) L ⟨surfacePolynomialMap a d.val, hd⟩
  have hEq (i : Fin 9) : f (equation a i) = 0 := by
    apply (map_equation_iff_signed a f.toRingHom (fun j =>
      hf ⟨signSum a j, Or.inl (Or.inr ⟨j, rfl⟩)⟩)).mpr _ i
    intro j
    change loc (surfacePolynomialMap a (signedEquation a j)) = 0
    have ht := signedSurfaceTraces_isMatched a h H
    rw [show surfacePolynomialMap a (signedEquation a j) =
      MvPolynomial.aeval
        (signedAffineCoordinates
          ⟨MvPolynomial.C (signedSurfaceTraces a).x, MvPolynomial.C (signedSurfaceTraces a).y,
            MvPolynomial.C (signedSurfaceTraces a).X, MvPolynomial.C (signedSurfaceTraces a).Y,
            MvPolynomial.C (signedSurfaceTraces a).z⟩ (MvPolynomial.X 0) (MvPolynomial.X 1))
        (signedEquation a j) from rfl, eval_signedEquation a _ _ _ _ j, map_zero]
    let C : SignedSurface a →+* FramedSurface a := MvPolynomial.C
    refine ⟨?_, ?_, ?_⟩
    · simpa only [ActiveData.map, map_sub, map_add, map_mul, map_pow, map_ofNat,
        IsScalarTower.algebraMap_apply k (SignedSurface a) (FramedSurface a),
        MvPolynomial.algebraMap_eq] using
        congrArg C ht.first
    · simpa only [ActiveData.map, map_sub, map_add, map_mul, map_pow, map_ofNat,
        IsScalarTower.algebraMap_apply k (SignedSurface a) (FramedSurface a),
        MvPolynomial.algebraMap_eq] using
        congrArg C ht.second
    · simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using congrArg C ht.third
  let F := orderZeroLift a (signedTests a tests) f hf hEq
  have hF (c : Coordinate) :
      F (σ (MvPolynomial.X c)) = loc (surfacePolynomialMap a (MvPolynomial.X c)) :=
    orderZeroLift_map a (signedTests a tests) f hf hEq (MvPolynomial.X c)
  have hg (p : FramedSurface a) : g (algebraMap (FramedSurface a) L p) = β p :=
    IsLocalization.lift_eq (M := M) (S := L) (g := β.toRingHom) hunit p
  have hleft : g.comp F = AlgHom.id k S := by
    refine orderZeroHom_ext (R := S) a (signedTests a tests) (g.comp F) (AlgHom.id k S) ?_
    intro c
    change g (F (σ (MvPolynomial.X c))) = σ (MvPolynomial.X c)
    rw [hF]
    change g (algebraMap (FramedSurface a) L (surfacePolynomialMap a (MvPolynomial.X c))) = _
    rw [hg]
    exact AlgHom.congr_fun hcomp _
  have hforward : F.comp β = loc := by
    apply MvPolynomial.algHom_ext'
    · have hsurface : F.comp α = loc.comp (IsScalarTower.toAlgHom k (SignedSurface a) _) := by
        apply signedSurfaceHom_ext a
        · change F (α (signedSurfaceTraces a).x) = loc (MvPolynomial.C (signedSurfaceTraces a).x)
          rw [hx]
          simpa only [surfacePolynomialMap, MvPolynomial.aeval_X, signedAffineCoordinates,
            t, quotientTraces, σ, handle] using hF (.inl .a03)
        · change F (α (signedSurfaceTraces a).y) = loc (MvPolynomial.C (signedSurfaceTraces a).y)
          rw [hy]
          simpa only [surfacePolynomialMap, MvPolynomial.aeval_X, signedAffineCoordinates,
            t, quotientTraces, σ, handle] using hF (.inl .b03)
        · change F (α (signedSurfaceTraces a).X) = loc (MvPolynomial.C (signedSurfaceTraces a).X)
          rw [hX]
          simpa only [surfacePolynomialMap, MvPolynomial.aeval_X, signedAffineCoordinates,
            t, quotientTraces, σ, handle] using hF (.inl .a12)
        · change F (α (signedSurfaceTraces a).Y) = loc (MvPolynomial.C (signedSurfaceTraces a).Y)
          rw [hY]
          simpa only [surfacePolynomialMap, MvPolynomial.aeval_X, signedAffineCoordinates,
            t, quotientTraces, σ, handle] using hF (.inl .b12)
        · change F (α (signedSurfaceTraces a).z) = loc (MvPolynomial.C (signedSurfaceTraces a).z)
          rw [hz]
          simpa only [surfacePolynomialMap, MvPolynomial.aeval_X, signedAffineCoordinates,
            t, quotientTraces, σ, handle] using hF (.inl .ab45)
      apply AlgHom.ext
      intro p
      change F (β (MvPolynomial.C p)) = loc (MvPolynomial.C p)
      rw [show β (MvPolynomial.C p) = α p from MvPolynomial.aevalTower_C _ _ _]
      exact AlgHom.congr_fun hsurface p
    · intro i
      change F (β (MvPolynomial.X i)) = loc (MvPolynomial.X i)
      fin_cases i
      · change F (β (MvPolynomial.X (0 : Fin 2))) = loc (MvPolynomial.X 0)
        simpa only [β, MvPolynomial.aevalTower_X, Matrix.cons_val_zero, surfacePolynomialMap,
          MvPolynomial.aeval_X, signedAffineCoordinates, handle] using hF (.inl .frame03)
      · change F (β (MvPolynomial.X (1 : Fin 2))) = loc (MvPolynomial.X 1)
        simpa only [β, MvPolynomial.aevalTower_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          surfacePolynomialMap, MvPolynomial.aeval_X, signedAffineCoordinates, handle] using
            hF (.inl .frame12)
  have hright : F.comp g = AlgHom.id k L := by
    refine IsLocalization.algHom_ext (R := k) (A := FramedSurface a) (L := L) (B := L) M ?_
    apply AlgHom.ext
    intro p
    change F (g (algebraMap (FramedSurface a) L p)) = loc p
    rw [hg]
    exact AlgHom.congr_fun hforward p
  exact AlgEquiv.ofAlgHom F g hright hleft

/-- The order-zero matched scalar ring is an integral domain on the prescribed
signed branch whenever the ordinary open contains a `k`-point. This gives the
domain required for the all-order comparison of Lemma 10.1
(X l.6113–6146, 6164–6170). -/
theorem orderZeroDomain (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (h : a.h03 ≠ 0) (H : a.h12 ≠ 0) (hc : a.c12 ^ 2 ≠ 4) (hC : a.c12 ≠ 0)
    (hδ : a.h03 * (4 - a.c03 ^ 2) ≠ 1)
    (point : OrderZeroRing a (signedTests a tests) →ₐ[k] k) :
    IsDomain (OrderZeroRing a (signedTests a tests)) := by
  let M := surfaceDenominators a tests
  let L := Localization M
  let e := orderZeroLocalizationEquiv a tests h H
  let p : L →ₐ[k] k := point.comp e.symm.toAlgHom
  let : IsDomain (SignedSurface a) := signedSurface_isDomain _ h H hc hC hδ
  let : IsDomain L := IsLocalization.isDomain_localization (fun q hq => by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hzero
    have hu := (IsLocalization.map_units (M := M) L ⟨q, hq⟩).map p
    change IsUnit (p (algebraMap (FramedSurface a) L q)) at hu
    rw [hzero, map_zero, map_zero] at hu
    exact not_isUnit_zero hu)
  exact e.injective.isDomain e

end ExoticS4.Handles.MatchedArcs
