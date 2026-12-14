module

public import ExoticS4.Paper.Handles.MatchedGenericCover
public import ExoticS4.Paper.Handles.MatchedExteriorCoordinates

/-!
# Coordinate ring of the signed matching surface

The signed equations of X 6124–6129 define the first conic, the second conic
over it, and the quadratic cover. The open conditions at the pin give an
integral coordinate ring before adjoining the two frame variables and inverting
the ordinary denominators (X 6132–6146).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open Polynomial ExoticS4.Characters

variable {k : Type} [Field k] [CharZero k]

/-- The first conic algebra (X l.6124–6126). -/
abbrev FirstConic (a : ActiveData k) :=
  AdjoinRoot (matchingFirstConic a.c03 a.h03)

/-- The first self trace on the first conic (X l.6124–6126). -/
def firstConicX (a : ActiveData k) : FirstConic a :=
  AdjoinRoot.of (matchingFirstConic a.c03 a.h03) X

/-- The second self trace on the first conic (X l.6124–6126). -/
def firstConicY (a : ActiveData k) : FirstConic a :=
  AdjoinRoot.root (matchingFirstConic a.c03 a.h03)

/-- The value of (x²-4) on the first conic (X l.6129). -/
def surfaceA (a : ActiveData k) : FirstConic a :=
  firstConicX a ^ 2 - 4

/-- The right-hand side of the second conic after the longitude parameter has
been divided out (X l.1184, 6126). -/
def surfaceB (a : ActiveData k) : FirstConic a :=
  (firstConicY a - 2) * algebraMap k (FirstConic a) a.h12⁻¹ +
    4 - (algebraMap k (FirstConic a) a.c12) ^ 2

/-- The fixed second meridian trace over the first conic (X l.6126). -/
def surfaceC (a : ActiveData k) : FirstConic a :=
  algebraMap k (FirstConic a) a.c12

/-- Coordinate ring of the signed surface of equations (3.6)–(3.7), X 6124–6129. -/
abbrev SignedSurface (a : ActiveData k) :=
  AdjoinRoot (matchingDoubleCover (surfaceC a) (surfaceB a) (surfaceA a))

omit [CharZero k] in
private theorem firstConic_of_injective (a : ActiveData k) :
    Function.Injective (AdjoinRoot.of (matchingFirstConic a.c03 a.h03)) := by
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (matchingFirstConic_monic _ _)
  rw [matchingFirstConic_degree]
  decide

omit [CharZero k] in
private theorem firstConic_algebraMap_injective (a : ActiveData k) :
    Function.Injective (algebraMap k (FirstConic a)) :=
  (firstConic_of_injective a).comp Polynomial.C_injective

omit [CharZero k] in
private theorem surfaceA_ne_zero (a : ActiveData k) : surfaceA a ≠ 0 := by
  intro h
  have hp : (X : k[X]) ^ 2 - 4 = 0 := (firstConic_of_injective a) (by
    simpa only [surfaceA, firstConicX, map_sub, map_pow, map_ofNat, map_zero] using h)
  have hc := congrArg (fun p : k[X] => p.coeff 2) hp
  simp [coeff_X_pow] at hc

omit [CharZero k] in
private theorem firstConicY_ne_scalar (a : ActiveData k) (c : k) :
    firstConicY a ≠ algebraMap k (FirstConic a) c := by
  intro h
  let p := matchingFirstConic a.c03 a.h03
  have hdeg : (p.natDegree : WithBot ℕ) = (2 : ℕ) := by
    rw [← degree_eq_natDegree (matchingFirstConic_monic _ _).ne_zero, matchingFirstConic_degree]
    rfl
  have hne := AdjoinRoot.mk_ne_zero_of_natDegree_lt (matchingFirstConic_monic a.c03 a.h03)
    (X_sub_C_ne_zero (C c : k[X])) (by
      rw [natDegree_X_sub_C]
      exact_mod_cast (show (1 : WithBot ℕ) < p.natDegree by rw [hdeg]; decide))
  apply hne
  rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  exact sub_eq_zero.mpr h

omit [CharZero k] in
private theorem surfaceB_ne_zero (a : ActiveData k) (hh : a.h12 ≠ 0) :
    surfaceB a ≠ 0 := by
  intro h
  apply firstConicY_ne_scalar a (2 + (a.c12 ^ 2 - 4) * a.h12)
  have hunit : IsUnit (algebraMap k (FirstConic a) a.h12⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hh)).map (algebraMap k (FirstConic a))
  have he : algebraMap k (FirstConic a) a.h12 * algebraMap k (FirstConic a) a.h12⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  apply hunit.mul_right_cancel
  simp only [surfaceB] at h
  simp only [map_add, map_sub, map_ofNat, map_mul, map_pow]
  linear_combination h - ((algebraMap k (FirstConic a) a.c12) ^ 2 - 4) * he

/-- The signed matching surface is integral under the active-parameter exclusions
verified at the generic pin (X l.1153–1189, 6124–6146). -/
theorem signedSurface_isDomain (a : ActiveData k)
    (hh : a.h03 ≠ 0) (hH : a.h12 ≠ 0) (hc : a.c12 ^ 2 ≠ 4) (hC : a.c12 ≠ 0)
    (hδ : a.h03 * (4 - a.c03 ^ 2) ≠ 1) : IsDomain (SignedSurface a) := by
  let : IsDomain (FirstConic a) := matchingFirstConic_isDomain _ _ hh hδ
  let : CharZero (FirstConic a) := charZero_of_injective_algebraMap
    (firstConic_algebraMap_injective a)
  have hc' : surfaceC a ^ 2 ≠ 4 := fun h =>
    hc ((firstConic_algebraMap_injective a) (by simpa [surfaceC, map_ofNat] using h))
  have hC' : surfaceC a ≠ 0 := fun h =>
    hC ((firstConic_algebraMap_injective a) (by simpa [surfaceC, map_ofNat] using h))
  exact matchingDoubleCover_isDomain _ _ _ hc' hC' (surfaceB_ne_zero a hH) (surfaceA_ne_zero a)

section Coordinates

variable {R : Type} [CommRing R] [Algebra k R]

/-- Base change the fixed meridian and longitude parameters (X l.6102–6104). -/
def ActiveData.map (a : ActiveData k) (f : k →+* R) : ActiveData R :=
  ⟨f a.c03, f a.c12, f a.h03, f a.h12⟩

omit [CharZero k] in
private theorem inv_parameter (s : k) (hs : s ≠ 0) :
    algebraMap k R s * algebraMap k R s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ hs, map_one]

private def firstConicLift (a : ActiveData k) (t : SignedHandleTraces R) (hh : a.h03 ≠ 0)
    (h₀ : (let p := a.map (algebraMap k R)
      IsMatched p.c03 p.h03 p.c12 p.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x))) :
    FirstConic a →ₐ[k] R :=
  AdjoinRoot.liftAlgHom (matchingFirstConic a.c03 a.h03) (aeval t.x : k[X] →ₐ[k] R) t.y (by
    simp only [matchingFirstConic, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      eval₂_ofNat, AlgHom.coe_toRingHom, map_sub, map_add, map_pow, map_mul, map_ofNat,
      aeval_C, aeval_X]
    have h := (h₀.first : t.x - 2 = _ )
    dsimp only [ActiveData.map] at h
    linear_combination -(algebraMap k R a.h03⁻¹) * h -
      (t.x ^ 2 + t.y ^ 2 + (algebraMap k R a.c03) ^ 2 -
        algebraMap k R a.c03 * t.x * t.y - 4) *
        inv_parameter (R := R) a.h03 hh)

private abbrev secondConicPolynomial (a : ActiveData k) :=
  matchingSecondConic (surfaceC a) (surfaceB a)

private def secondConicLift (a : ActiveData k) (t : SignedHandleTraces R)
    (hh : a.h03 ≠ 0) (hH : a.h12 ≠ 0)
    (h₀ : (let p := a.map (algebraMap k R)
      IsMatched p.c03 p.h03 p.c12 p.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x))) :
    AdjoinRoot (secondConicPolynomial a) →ₐ[k] R :=
  let f := firstConicLift a t hh h₀
  AdjoinRoot.liftAlgHom _ (aevalTower f t.X) t.Y (by
    simp only [secondConicPolynomial, matchingSecondConic, eval₂_sub, eval₂_add, eval₂_mul,
      eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat, AlgHom.coe_toRingHom, map_sub, map_pow, map_mul,
      aevalTower_X, aevalTower_C, surfaceB, surfaceC, map_add, map_ofNat, AlgHom.commutes]
    have hy : f (firstConicY a) = t.y := by
      simp [f, firstConicLift, firstConicY]
    rw [hy]
    have h := h₀.second
    dsimp only [ActiveData.map] at h
    linear_combination -(algebraMap k R a.h12⁻¹) * h -
      (t.X ^ 2 + t.Y ^ 2 + (algebraMap k R a.c12) ^ 2 -
        algebraMap k R a.c12 * t.X * t.Y - 4) * inv_parameter (R := R) a.h12 hH)

variable (a : ActiveData k)

private abbrev coverPolynomial := matchingDoubleCover (surfaceC a) (surfaceB a) (surfaceA a)

private abbrev secondToSurface : AdjoinRoot (secondConicPolynomial a) →+* SignedSurface a :=
  AdjoinRoot.of (coverPolynomial a)

private abbrev firstToSurface : FirstConic a →+* SignedSurface a :=
  (secondToSurface a).comp ((AdjoinRoot.of (secondConicPolynomial a)).comp C)

/-- The five trace coordinates in the signed surface. The product trace
is recovered from (Z) by (z=(Z+Xx)/2) (X l.6127–6129). -/
@[no_expose] def signedSurfaceTraces : SignedHandleTraces (SignedSurface a) :=
  let x := firstToSurface a (firstConicX a)
  let y := firstToSurface a (firstConicY a)
  let X := secondToSurface a (secondConicX (surfaceC a) (surfaceB a))
  let Y := secondToSurface a (secondConicY (surfaceC a) (surfaceB a))
  let Z := AdjoinRoot.root (coverPolynomial a)
  ⟨x, y, X, Y, (Z + X * x) * algebraMap k (SignedSurface a) 2⁻¹⟩

/-- A tuple of traces satisfying the signed matching equations induces an algebra map
out of their successive monic quotients (X l.6124–6129). -/
@[no_expose] def signedSurfaceLift (t : SignedHandleTraces R)
    (hh : a.h03 ≠ 0) (hH : a.h12 ≠ 0)
    (h₀ : (let p := a.map (algebraMap k R)
      IsMatched p.c03 p.h03 p.c12 p.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x))) :
    SignedSurface a →ₐ[k] R :=
  let f := secondConicLift a t hh hH h₀
  AdjoinRoot.liftAlgHom _ f (2 * t.z - t.X * t.x) (by
    have hx : f (AdjoinRoot.of (secondConicPolynomial a) (C (firstConicX a))) = t.x := by
      simp [f, secondConicLift, firstConicLift, firstConicX, aevalTower_C]
    have hA : f (AdjoinRoot.of (secondConicPolynomial a) (C (surfaceA a))) = t.x ^ 2 - 4 := by
      simp only [surfaceA, map_sub, map_pow, map_ofNat, hx]
    have hX : f (secondConicX (surfaceC a) (surfaceB a)) = t.X := by
      simp [f, secondConicLift, secondConicX, aevalTower_X]
    have hY : f (secondConicY (surfaceC a) (surfaceB a)) = t.Y := by
      simp [f, secondConicLift, secondConicY]
    rw [matchingDoubleCover, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    simp only [matchingDiscriminant, map_add, map_mul, map_sub, map_pow, map_ofNat]
    change _ - (f (AdjoinRoot.of (secondConicPolynomial a) (C (surfaceA a))) *
      (f (secondConicX (surfaceC a) (surfaceB a)) ^ 2 - 4) +
      4 * (f (secondConicY (surfaceC a) (surfaceB a)) - 2)) = 0
    rw [hA, hX, hY]
    linear_combination h₀.third)

/-- The induced algebra map recovers each signed trace (X l.6124–6131). -/
theorem signedSurfaceLift_traces (t : SignedHandleTraces R)
    (hh : a.h03 ≠ 0) (hH : a.h12 ≠ 0)
    (h₀ : (let p := a.map (algebraMap k R)
      IsMatched p.c03 p.h03 p.c12 p.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x))) :
    let f := signedSurfaceLift a t hh hH h₀
    let u := signedSurfaceTraces a
    f u.x = t.x ∧ f u.y = t.y ∧ f u.X = t.X ∧ f u.Y = t.Y ∧ f u.z = t.z := by
  have hhalf : (2 : R) * algebraMap k R 2⁻¹ = 1 := by
    simpa only [map_ofNat] using inv_parameter (R := R) (2 : k) (by norm_num)
  simp only [signedSurfaceTraces, signedSurfaceLift, secondToSurface, firstToSurface,
    RingHom.comp_apply, AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root,
    secondConicLift, aevalTower_C, aevalTower_X, firstConicLift, firstConicX, firstConicY,
    secondConicX, secondConicY, aeval_X, map_mul, map_add, AlgHom.commutes, sub_add_cancel]
  rw [mul_comm (2 : R) t.z, mul_assoc, hhalf, mul_one]
  simp

omit [CharZero k] in
private theorem firstToSurface_scalar (c : k) :
    firstToSurface a (algebraMap k (FirstConic a) c) = algebraMap k (SignedSurface a) c := rfl

omit [CharZero k] in
private theorem firstConic_equation (hh : a.h03 ≠ 0) :
    let c := algebraMap k (FirstConic a) a.c03
    let h := algebraMap k (FirstConic a) a.h03
    let x := firstConicX a
    let y := firstConicY a
    x - 2 = h * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4) := by
  dsimp only
  let p := matchingFirstConic a.c03 a.h03
  have he : AdjoinRoot.mk p p = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk p
    (X ^ 2 - C (C a.c03 * X) * X + C (X ^ 2 + C (a.c03 ^ 2 - 4) - C a.h03⁻¹ * (X - 2))) =
      0 at he
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at he
  change firstConicY a ^ 2 - algebraMap k (FirstConic a) a.c03 * firstConicX a *
    firstConicY a + (firstConicX a ^ 2 + (algebraMap k (FirstConic a) a.c03 ^ 2 - 4) -
      algebraMap k (FirstConic a) a.h03⁻¹ * (firstConicX a - 2)) = 0 at he
  linear_combination -(algebraMap k (FirstConic a) a.h03) * he -
    (firstConicX a - 2) * inv_parameter (R := FirstConic a) a.h03 hh

omit [CharZero k] in
private theorem secondConic_equation :
    let i := AdjoinRoot.of (secondConicPolynomial a)
    let X := secondConicX (surfaceC a) (surfaceB a)
    let Y := secondConicY (surfaceC a) (surfaceB a)
    Y ^ 2 - i (C (surfaceC a)) * X * Y + (X ^ 2 - i (C (surfaceB a))) = 0 := by
  let p := secondConicPolynomial a
  have he : AdjoinRoot.mk p p = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk p
    (X ^ 2 - C (C (surfaceC a) * X) * X + C (X ^ 2 - C (surfaceB a))) = 0 at he
  simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at he
  exact he

omit [CharZero k] in
private theorem firstToSurface_surfaceC :
    firstToSurface a (surfaceC a) = algebraMap k (SignedSurface a) a.c12 := rfl

/-- The coordinate functions on the signed surface satisfy all three equations
of Lemma 10.1 (X l.6124–6129). -/
theorem signedSurfaceTraces_isMatched (hh : a.h03 ≠ 0) (hH : a.h12 ≠ 0) :
    let p := a.map (algebraMap k (SignedSurface a))
    let t := signedSurfaceTraces a
    IsMatched p.c03 p.h03 p.c12 p.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x) := by
  refine ⟨?_, ?_, ?_⟩
  · have he := congrArg (firstToSurface a) (firstConic_equation a hh)
    simpa only [signedSurfaceTraces, ActiveData.map, map_sub, map_add, map_mul, map_pow, map_ofNat,
      firstToSurface_scalar] using he
  · let t := signedSurfaceTraces a
    let c := algebraMap k (SignedSurface a) a.c12
    let h := algebraMap k (SignedSurface a) a.h12
    let hInv := algebraMap k (SignedSurface a) a.h12⁻¹
    have he := congrArg (secondToSurface a) (secondConic_equation a)
    simp only [map_sub, map_add, map_mul, map_pow, map_zero] at he
    change t.Y ^ 2 - firstToSurface a (surfaceC a) * t.X * t.Y +
      (t.X ^ 2 - firstToSurface a (surfaceB a)) = 0 at he
    rw [firstToSurface_surfaceC] at he
    have hb : firstToSurface a (surfaceB a) = (t.y - 2) * hInv + 4 - c ^ 2 := by
      simp only [surfaceB, map_sub, map_add, map_mul, map_ofNat, map_pow, firstToSurface_scalar]
      rfl
    rw [hb] at he
    change t.y - 2 = h * (t.X ^ 2 + t.Y ^ 2 + c ^ 2 - c * t.X * t.Y - 4)
    have hu : h * hInv = 1 := inv_parameter _ hH
    linear_combination -h * he - (t.y - 2) * hu
  · let t := signedSurfaceTraces a
    let z := AdjoinRoot.root (coverPolynomial a)
    have hhalf : (2 : SignedSurface a) * algebraMap k (SignedSurface a) 2⁻¹ = 1 := by
      simpa only [map_ofNat] using inv_parameter (R := SignedSurface a) (2 : k) (by norm_num)
    have hz : 2 * t.z - t.X * t.x = z := by
      change 2 * ((z + t.X * t.x) * algebraMap k (SignedSurface a) 2⁻¹) - t.X * t.x = z
      linear_combination (z + t.X * t.x) * hhalf
    change (2 * t.z - t.X * t.x) ^ 2 = _
    rw [hz]
    have he : AdjoinRoot.mk (coverPolynomial a) (coverPolynomial a) = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk (coverPolynomial a) (X ^ 2 -
      C (matchingDiscriminant (surfaceC a) (surfaceB a) (surfaceA a))) = 0 at he
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at he
    have ha : firstToSurface a (surfaceA a) = t.x ^ 2 - 4 := by
      simp only [surfaceA, map_sub, map_pow, map_ofNat]
      rfl
    simp only [matchingDiscriminant, map_add, map_mul, map_sub, map_pow, map_ofNat] at he
    change z ^ 2 - (firstToSurface a (surfaceA a) * (t.X ^ 2 - 4) + 4 * (t.Y - 2)) = 0 at he
    rw [ha] at he
    linear_combination he

/-- The five signed trace coordinates determine an algebra map out of the
matching surface (X l.6127–6131). -/
theorem signedSurfaceHom_ext (f g : SignedSurface a →ₐ[k] R)
    (hx : f (signedSurfaceTraces a).x = g (signedSurfaceTraces a).x)
    (hy : f (signedSurfaceTraces a).y = g (signedSurfaceTraces a).y)
    (hX : f (signedSurfaceTraces a).X = g (signedSurfaceTraces a).X)
    (hY : f (signedSurfaceTraces a).Y = g (signedSurfaceTraces a).Y)
    (hz : f (signedSurfaceTraces a).z = g (signedSurfaceTraces a).z) : f = g := by
  apply AlgHom.toRingHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext'
      · apply AdjoinRoot.ringHom_ext
        · apply Polynomial.ringHom_ext'
          · apply RingHom.ext
            intro c
            change f (algebraMap k (SignedSurface a) c) = g (algebraMap k (SignedSurface a) c)
            rw [f.commutes, g.commutes]
          · exact hx
        · exact hy
      · exact hX
    · exact hY
  · let t := signedSurfaceTraces a
    let Z := AdjoinRoot.root (coverPolynomial a)
    have hhalf : (2 : SignedSurface a) * algebraMap k (SignedSurface a) 2⁻¹ = 1 := by
      simpa only [map_ofNat] using inv_parameter (R := SignedSurface a) (2 : k) (by norm_num)
    have he : 2 * t.z - t.X * t.x = Z := by
      change 2 * ((Z + t.X * t.x) * algebraMap k (SignedSurface a) 2⁻¹) - t.X * t.x = Z
      linear_combination (Z + t.X * t.x) * hhalf
    change f Z = g Z
    rw [← he, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_ofNat, map_ofNat]
    change f t.x = g t.x at hx
    change f t.X = g t.X at hX
    change f t.z = g t.z at hz
    rw [hx, hX, hz]

end Coordinates

end ExoticS4.Handles.MatchedArcs
