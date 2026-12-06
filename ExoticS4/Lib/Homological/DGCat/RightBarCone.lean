/-
Exactness of the two-sided bar in its right-module argument (X l.253–258).
-/
module

public import ExoticS4.Lib.Strict.BarFirst
public import ExoticS4.Lib.Homological.DGCat.BarMapRight
public import ExoticS4.Lib.Homological.DGCat.BarAcyclic
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# Testing right-module cones

The suspension sits on the first factor, so its projection changes the sign of
the full bar differential. This gives a chain isomorphism with the cone of the
tested map and yields quasi-isomorphism invariance over a field.
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A chain map with acyclic cone induces an isomorphism on cohomology (X l.253–258). -/
theorem Hom.quasiIso_of_acyclic_cone (f : Hom A B) (h : (cone f).Acyclic) : f.QuasiIso := by
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩
  · intro ξ hξ
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    rw [f.mapH_cls, cls_eq_zero_iff_exists] at hξ
    obtain ⟨y, hy⟩ := hξ
    obtain ⟨u, hu⟩ := h.cycle_bounds (x, -y)
      (by simp [cone, hx, hy])
    exact (cls_eq_zero_iff_exists A x hx).2
      ⟨-u.1, by simpa [cone] using congrArg Prod.fst hu⟩
  · intro ξ
    obtain ⟨y, hy, rfl⟩ := exists_cls ξ
    obtain ⟨u, hu⟩ := h.cycle_bounds (0, y)
      (by simp [cone, hy])
    have hx : A.d u.1 = 0 := neg_eq_zero.mp (by
      simpa [cone] using congrArg Prod.fst hu)
    refine ⟨A.cls u.1 hx, (f.mapH_cls _ hx).trans ?_⟩
    exact (cls_eq_of_sub_eq_d B hy (f.map_closed hx) u.2
      (eq_sub_of_add_eq' (by simpa [cone] using congrArg Prod.snd hu))).symm

end ExoticS4.GComplex

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k} {M N : C.RightModule}
variable (φ : M.Hom N) (L : C.LeftModule)

/-- Projection onto the suspended first component of a right-module cone. -/
def rightConeFst (c : C.Obj) :
    ((RightModule.cone φ).obj c).V →ₗ[k] (M.obj c).V :=
  LinearMap.fst k _ _

/-- Projection onto the unsuspended component of a right-module cone. -/
def rightConeSnd (c : C.Obj) :
    ((RightModule.cone φ).obj c).V →ₗ[k] (N.obj c).V :=
  LinearMap.snd k _ _

private def rightConeInl (c : C.Obj) :
    (M.obj c).V →ₗ[k] ((RightModule.cone φ).obj c).V :=
  LinearMap.inl k _ _

private def rightConeInr (c : C.Obj) :
    (N.obj c).V →ₗ[k] ((RightModule.cone φ).obj c).V :=
  LinearMap.inr k _ _

private theorem barMapFirst_zero {P Q : C.RightModule} :
    barMapFirst (M := P) (M' := Q) 0 L = 0 :=
  (barMapFirstLinear P Q L).map_zero

private theorem barMapFirst_neg {P Q : C.RightModule}
    (g : ∀ c, (P.obj c).V →ₗ[k] (Q.obj c).V) :
    barMapFirst (-g) L = -barMapFirst g L :=
  (barMapFirstLinear P Q L).map_neg g

private theorem barMapFirst_app :
    barMapFirst (fun c => (φ.app c).f) L = (barMapRight φ L).f :=
  barTensor_ext fun s y => (barMapFirst_incl _ L s y).trans (barMapRV_incl φ L s y).symm

private theorem rightConeFst_d :
    (barTensor M L).d ∘ₗ barMapFirst (rightConeFst φ) L =
      -(barMapFirst (rightConeFst φ) L ∘ₗ (barTensor (RightModule.cone φ) L).d) := by
  simpa only [barMapFirst_zero, barMapFirst_neg, LinearMap.neg_comp, zero_add] using
    barMapFirst_d (rightConeFst φ) 0 (-rightConeFst φ)
      (fun c p => by
        rcases p with ⟨x, y⟩
        change (M.obj c).d x = 0 + -((GComplex.cone (φ.app c)).d (x, y)).1
        rw [GComplex.cone_d_apply, zero_add, neg_neg])
      (fun c p => by
        change (M.obj c).sgn p.1 = -((GComplex.cone (φ.app c)).sgn p).1
        exact (neg_neg _).symm)
      (fun a b p f => by
        change -((RightModule.cone φ).actR a b p f).1 = M.actR a b (-p.1) f
        rw [map_neg]
        rfl)
      L

private theorem rightConeSnd_d :
    (barTensor N L).d ∘ₗ barMapFirst (rightConeSnd φ) L =
      -barMapFirst (fun c => (φ.app c).f ∘ₗ rightConeFst φ c) L +
        barMapFirst (rightConeSnd φ) L ∘ₗ (barTensor (RightModule.cone φ) L).d := by
  simpa only [barMapFirst_neg] using
    barMapFirst_d (rightConeSnd φ) (-(fun c => (φ.app c).f ∘ₗ rightConeFst φ c))
      (rightConeSnd φ)
      (fun c p => by
        rcases p with ⟨x, y⟩
        change (N.obj c).d y = -(φ.app c).f x + ((GComplex.cone (φ.app c)).d (x, y)).2
        rw [GComplex.cone_d_apply, neg_add_cancel_left])
      (fun _ p => by rfl)
      (fun _ _ _ _ => rfl)
      L

/-- The bar of a right-module cone maps to the cone of the bar map by the two
projections on the first factor (X l.253–258). -/
noncomputable def rightBarCone :
    GComplex.Hom (barTensor (RightModule.cone φ) L) (GComplex.cone (barMapRight φ L)) where
  f := LinearMap.prod (barMapFirst (rightConeFst φ) L) (barMapFirst (rightConeSnd φ) L)
  comm := by
    refine LinearMap.ext fun x => ?_
    change (barMapFirst (rightConeFst φ) L ((barTensor (RightModule.cone φ) L).d x),
      barMapFirst (rightConeSnd φ) L ((barTensor (RightModule.cone φ) L).d x)) =
      (GComplex.cone (barMapRight φ L)).d
        (barMapFirst (rightConeFst φ) L x, barMapFirst (rightConeSnd φ) L x)
    rw [GComplex.cone_d_apply]
    refine Prod.ext ?_ ?_
    · have h := LinearMap.congr_fun (rightConeFst_d φ L) x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h
      exact (neg_eq_iff_eq_neg.mpr h).symm
    · have h := LinearMap.congr_fun (rightConeSnd_d φ L) x
      simp only [← barMapFirst_comp, barMapFirst_app, LinearMap.comp_apply,
        LinearMap.add_apply, LinearMap.neg_apply] at h
      change _ = _ + (barTensor N L).d (barMapFirst (rightConeSnd φ) L x)
      rw [h, ← add_assoc, add_neg_cancel, zero_add]
  deg_le h q x hx := by
    change (barMapFirst (rightConeFst φ) L x, barMapFirst (rightConeSnd φ) L x) ∈
      (GComplex.cone (barMapRight φ L)).deg h q
    refine (GComplex.mem_cone_deg _).2 ⟨?_, ?_⟩
    · simpa only [add_comm 1 h, zero_add] using
        barMapFirst_bideg 1 0 (rightConeFst φ)
          (fun c a b p hp => by
            change p.1 ∈ (M.obj c).deg (1 + a) (0 + b)
            simpa only [add_comm 1 a, zero_add] using (GComplex.mem_cone_deg (φ.app c)).1 hp |>.1)
          L h q x hx
    · simpa only [zero_add] using barMapFirst_bideg 0 0 (rightConeSnd φ)
        (fun c a b p hp => by
          change p.2 ∈ (N.obj c).deg (0 + a) (0 + b)
          simpa only [zero_add] using (GComplex.mem_cone_deg (φ.app c)).1 hp |>.2) L h q x hx

private theorem rightBarCone_leftInverse :
    Function.LeftInverse
      (fun p => barMapFirst (rightConeInl φ) L p.1 + barMapFirst (rightConeInr φ) L p.2)
      (rightBarCone φ L).f := by
  intro x
  change ((barMapFirst (rightConeInl φ) L ∘ₗ barMapFirst (rightConeFst φ) L) +
    (barMapFirst (rightConeInr φ) L ∘ₗ barMapFirst (rightConeSnd φ) L)) x = x
  rw [barMapFirst_comp, barMapFirst_comp, ← barMapFirst_add]
  exact (LinearMap.congr_fun (barMapFirst_congr (L := L) (M := RightModule.cone φ)
    (M' := RightModule.cone φ) (g' := fun _ => LinearMap.id)
    (fun _ p => Prod.ext (add_zero p.1) (zero_add p.2))) x).trans
    (LinearMap.congr_fun (barMapFirst_id _ L) x)

private theorem rightBarCone_rightInverse :
    Function.RightInverse
      (fun p => barMapFirst (rightConeInl φ) L p.1 + barMapFirst (rightConeInr φ) L p.2)
      (rightBarCone φ L).f := by
  rintro ⟨x, y⟩
  refine Prod.ext ?_ ?_
  · change barMapFirst (rightConeFst φ) L
      (barMapFirst (rightConeInl φ) L x + barMapFirst (rightConeInr φ) L y) = x
    have h₁ : (fun c => rightConeFst φ c ∘ₗ rightConeInl φ c) = fun _ => LinearMap.id :=
      rfl
    have h₂ : (fun c => rightConeFst φ c ∘ₗ rightConeInr φ c) = 0 :=
      funext fun _ => LinearMap.ext fun _ => rfl
    rw [map_add, ← LinearMap.comp_apply, barMapFirst_comp, ← LinearMap.comp_apply,
      barMapFirst_comp, h₁, h₂, barMapFirst_id, barMapFirst_zero]
    exact add_zero x
  · change barMapFirst (rightConeSnd φ) L
      (barMapFirst (rightConeInl φ) L x + barMapFirst (rightConeInr φ) L y) = y
    have h₁ : (fun c => rightConeSnd φ c ∘ₗ rightConeInl φ c) = 0 :=
      funext fun _ => LinearMap.ext fun _ => rfl
    have h₂ : (fun c => rightConeSnd φ c ∘ₗ rightConeInr φ c) = fun _ => LinearMap.id :=
      rfl
    rw [map_add, ← LinearMap.comp_apply, barMapFirst_comp, ← LinearMap.comp_apply,
      barMapFirst_comp, h₁, h₂, barMapFirst_zero, barMapFirst_id]
    exact zero_add y

/-- The chain map comparing the two right-module cones is bijective (X l.253–258). -/
theorem rightBarCone_bijective : Function.Bijective (rightBarCone φ L).f :=
  ⟨(rightBarCone_leftInverse φ L).injective,
    (rightBarCone_rightInverse φ L).surjective⟩

/-- The two-sided bar preserves objectwise quasi-isomorphisms in the right variable
over a field (X l.253–258). -/
theorem barMapRight_quasiIso {K : Type} [Field K] {D : DGCat K}
    {P Q : D.RightModule} (f : P.Hom Q) (X : D.LeftModule)
    (hf : ∀ c, (f.app c).QuasiIso) : (barMapRight f X).QuasiIso := by
  have h := barTensor_acyclic_right (RightModule.cone f) X
    (fun c => (f.app c).acyclic_cone (hf c))
  have he := (rightBarCone f X).quasiIso_of_bijective (rightBarCone_bijective f X)
  exact (barMapRight f X).quasiIso_of_acyclic_cone fun ξ =>
    (he.2 ξ).elim fun η hη => hη ▸ (congrArg (rightBarCone f X).mapH (h η)).trans (map_zero _)

end ExoticS4.DGCat
