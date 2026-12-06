/-
Boundary and ordered normal/radius orientations (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.OrientationExact
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation

/-!
# The input-boundary sign

The two normal coordinates have even dimension. Moving the scalar radial
coordinate past them therefore introduces no sign. In dimension two the
outward-first boundary orientation agrees with the tangent-first kernel
orientation for an inward-increasing scalar coordinate.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Module TauCeti Function

/-- F l.596-598: collapse an exact tangent/radius/normal tower, retaining the
independently ordered normal-then-radius quotient. The normal factor has even
rank, so exchanging the two quotient factors costs no sign. -/
theorem shortExact_normal_radius
    {B U V N : Type*} [AddCommGroup B] [Module ℝ B]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup N] [Module ℝ N]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ U] [FiniteDimensional ℝ N]
    {b : B →ₗ[ℝ] U} {r : U →ₗ[ℝ] ℝ} {j : U →ₗ[ℝ] V}
    {d : V →ₗ[ℝ] N} {h : V →ₗ[ℝ] ℝ}
    (hb : Injective b) (hbr : Exact b r) (hr : Surjective r)
    (hj : Injective j) (hjd : Exact j d) (hd : Surjective d)
    (hh : h.comp j = r)
    (hbdh : Exact (j.comp b) (d.prod h)) (hdh : Surjective (d.prod h))
    (o : _root_.Orientation ℝ B (Fin 1)) (oN : _root_.Orientation ℝ N (Fin 2))
    (hB : finrank ℝ B = 1) (hU : finrank ℝ U = 2) (hN : finrank ℝ N = 2) :
    _root_.Orientation.shortExact hj hjd hd
      (_root_.Orientation.shortExact hb hbr hr o (Basis.singleton (Fin 1) ℝ).orientation
        hB (finrank_self ℝ)) oN hU hN =
      _root_.Orientation.shortExact (LinearMap.injective_comp hj hb) hbdh hdh o
        (_root_.Orientation.prod oN (Basis.singleton (Fin 1) ℝ).orientation hN (finrank_self ℝ))
        hB (by simp [hN]) := by
  have H := _root_.Orientation.shortExact_shortExact hb hbr hr hj hjd hd hh
    o (Basis.singleton (Fin 1) ℝ).orientation oN hB (finrank_self ℝ) hN hU
  have E := _root_.Orientation.map_shortExact (LinearMap.injective_comp hj hb)
    (hbr.comp_prod hjd hh)
    (LinearMap.surjective_prod_of_comp_eq_zero hjd.linearMap_comp_eq_zero (hh ▸ hr) hd)
    hB (show finrank ℝ (ℝ × N) = 3 by simp [hN])
    (LinearMap.injective_comp hj hb) hbdh hdh
    (LinearEquiv.refl ℝ B) (LinearEquiv.refl ℝ V) (LinearEquiv.prodComm ℝ ℝ N)
    rfl rfl o
    (_root_.Orientation.prod (Basis.singleton (Fin 1) ℝ).orientation oN (finrank_self ℝ) hN)
  simp only [_root_.Orientation.map_prodComm_prod_of_even
    (Basis.singleton (Fin 1) ℝ).orientation oN (finrank_self ℝ) hN (by decide),
    finCongr_refl, _root_.Orientation.reindex_refl, _root_.Orientation.map_refl,
    Equiv.refl_apply] at H E
  exact H.trans E

/-- The coordinate-zero boundary of an oriented surface is the tangent-first
kernel of every scalar coordinate increasing inward. Both sign reversals are
visible: outward is negative coordinate zero, and the tangent is ordered first. -/
theorem shortExact_halfSpaceBoundary
    (r : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 < a)
    (hra : ∀ v, r v = a * v 0)
    (hbr : Exact (euclideanHalfSpaceBoundaryParam 1).toLinearMap r)
    (hr : Surjective r)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :
    _root_.Orientation.shortExact (euclideanHalfSpaceBoundaryParam_injective 1) hbr hr
      (_root_.Orientation.halfSpaceBoundaryOrientation o)
      (Basis.singleton (Fin 1) ℝ).orientation (by simp) (finrank_self ℝ) = o := by
  let b := (_root_.Orientation.halfSpaceBoundaryOrientation o).someBasis (by simp)
  let t : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ => a⁻¹ • EuclideanSpace.single 0 1
  have ht : ∀ i, r (t i) = Basis.singleton (Fin 1) ℝ i := by
    simp [t, hra, ha.ne', Basis.singleton_apply]
  let B := (Basis.ofExactLift (euclideanHalfSpaceBoundaryParam_injective 1) hbr b
    (Basis.singleton (Fin 1) ℝ) t ht).reindex finSumFinEquiv
  let C := (B.unitsSMul (Function.update 1 (1 : Fin 2) (-1))).reindex (Equiv.swap 0 1)
  have hCB : C.orientation = B.orientation := by
    simp [C, Basis.orientation_reindex, _root_.Orientation.reindex_perm,
      Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), B.orientation_neg_single 1,
      Module.Ray.units_smul_of_neg (-1 : ℝˣ) (by norm_num)]
  have hC : ⇑C = Fin.cons (-t 0) (fun i => euclideanHalfSpaceBoundaryParam 1 (b i)) := by
    suffices hc : (Basis.ofExactLift (euclideanHalfSpaceBoundaryParam_injective 1)
        hbr b (Basis.singleton (Fin 1) ℝ) t ht) (finSumFinEquiv.symm (1 : Fin 2)) = t 0 ∧
        (Basis.ofExactLift (euclideanHalfSpaceBoundaryParam_injective 1)
          hbr b (Basis.singleton (Fin 1) ℝ) t ht) (finSumFinEquiv.symm (0 : Fin 2)) =
            euclideanHalfSpaceBoundaryParam 1 (b 0) by
      simpa [funext_iff, Fin.forall_fin_two, C, B, Basis.unitsSMul_apply,
        Basis.reindex_apply, finSumFinEquiv] using hc
    exact ⟨Basis.ofExactLift_inr _ _ _ _ _ _ _, Basis.ofExactLift_inl _ _ _ _ _ _ _⟩
  have hv : (-t 0) 0 < 0 := by simpa [t] using neg_neg_of_pos (inv_pos.mpr ha)
  have hCo : C.orientation = o :=
    (_root_.Orientation.halfSpaceBoundaryOrientation_spec o hv b C hC).mp
      (_root_.Orientation.someBasis_orientation _ _)
  simpa only [b, _root_.Orientation.someBasis_orientation] using
    (_root_.Orientation.shortExact_basis_orientation
      (euclideanHalfSpaceBoundaryParam_injective 1) hbr hr (by simp) (finrank_self ℝ)
      b (Basis.singleton (Fin 1) ℝ) B (fun i => by simp only [B, Basis.reindex_apply,
        finSumFinEquiv_symm_apply_castAdd, Basis.ofExactLift_inl, ContinuousLinearMap.coe_coe])
      (fun i => by simp only [B, Basis.reindex_apply,
        finSumFinEquiv_symm_apply_natAdd, Basis.ofExactLift_inr, ht])).trans (hCB.symm.trans hCo)

/-- A positive multiple of the inward coordinate has exactly the canonical
boundary hyperplane as its kernel. -/
theorem exact_boundaryParam_of_pos
    (r : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 < a)
    (hra : ∀ v, r v = a * v 0) :
    Exact (euclideanHalfSpaceBoundaryParam 1).toLinearMap r := by
  intro v
  simp [hra, ha.ne', range_euclideanHalfSpaceBoundaryParam]

/-- An inward-increasing coordinate is surjective on the tangent plane. -/
theorem surjective_boundaryCoordinate_of_pos
    (r : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 < a)
    (hra : ∀ v, r v = a * v 0) : Surjective r := by
  exact fun t => ⟨(a⁻¹ * t) • EuclideanSpace.single 0 1, by simp [hra, ha.ne']⟩

/-- The induced boundary orientation is the independently ordered normal/radius
kernel orientation, whenever radius increases inward at the input boundary. -/
theorem halfSpaceBoundary_eq_normalRadius
    {V N : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    [FiniteDimensional ℝ N]
    (j : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] V) (d : V →ₗ[ℝ] N) (h : V →ₗ[ℝ] ℝ)
    (hj : Injective j) (hjd : Exact j d) (hd : Surjective d)
    {a : ℝ} (ha : 0 < a) (hra : ∀ v, h (j v) = a * v 0)
    (hbdh : Exact (j.comp (euclideanHalfSpaceBoundaryParam 1).toLinearMap) (d.prod h))
    (hdh : Surjective (d.prod h))
    (oV : _root_.Orientation ℝ V (Fin 4))
    (oN : _root_.Orientation ℝ N (Fin 2)) (hN : finrank ℝ N = 2)
    (oU : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (hoU : _root_.Orientation.shortExact hj hjd hd oU oN (by simp) hN = oV) :
    _root_.Orientation.shortExactLeft
      (LinearMap.injective_comp hj (euclideanHalfSpaceBoundaryParam_injective 1)) hbdh hdh
      (by simp) (by simp [hN]) oV
      (_root_.Orientation.prod oN (Basis.singleton (Fin 1) ℝ).orientation hN (finrank_self ℝ)) =
        _root_.Orientation.halfSpaceBoundaryOrientation oU := by
  apply (_root_.Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _).mpr
  have H := shortExact_normal_radius (euclideanHalfSpaceBoundaryParam_injective 1)
    (exact_boundaryParam_of_pos (h.comp j) ha hra)
    (surjective_boundaryCoordinate_of_pos (h.comp j) ha hra) hj hjd hd rfl hbdh hdh
    (_root_.Orientation.halfSpaceBoundaryOrientation oU) oN (by simp) (by simp) hN
  rw [shortExact_halfSpaceBoundary (h.comp j) ha hra] at H
  exact H.symm.trans hoU

/-- Joint surjectivity restricts to surjectivity of the scalar on the exact kernel. -/
theorem surjective_scalar_on_exact_kernel
    {U V N : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup N] [Module ℝ N]
    {j : U →ₗ[ℝ] V} {d : V →ₗ[ℝ] N} {h : V →ₗ[ℝ] ℝ}
    (hj : Exact j d) (hs : Surjective (d.prod h)) : Surjective (h.comp j) := by
  exact fun t => let ⟨v, hv⟩ := hs (0, t)
    let ⟨u, hu⟩ := (hj v).mp (congrArg Prod.fst hv)
    ⟨u, (congrArg h hu).trans (congrArg Prod.snd hv)⟩

/-- Induced orientations depend on the exact linear maps, not on proofs of their
rank and exactness properties. This form permits dependent chart comparisons. -/
theorem shortExactLeft_congr
    {U V N : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ U] [FiniteDimensional ℝ N]
    {f f' : U →ₗ[ℝ] V} {g g' : V →ₗ[ℝ] N}
    (hf : f = f') (hg : g = g')
    (hi : Injective f) (he : Exact f g) (hs : Surjective g)
    (hi' : Injective f') (he' : Exact f' g') (hs' : Surjective g')
    {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (ov : _root_.Orientation ℝ V (Fin (a + c))) (oN : _root_.Orientation ℝ N (Fin c)) :
    _root_.Orientation.shortExactLeft hi he hs ha hc ov oN =
      _root_.Orientation.shortExactLeft hi' he' hs' ha hc ov oN := by
  subst f'
  subst g'
  rfl

end ExoticS4.Movie
