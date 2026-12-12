module

public import ExoticS4.Lib.Annular.BandMateComparison

/-!
# The signed representer test in the homotopy category

F 1272–1283 specifies a marking by movie maps up to homotopy. In a strict
bimodule presentation, a primitive of the discrepancy at a representer acts by
postcomposition on its whole free input, including nonclosed chains.
This calculation is pointwise in the other disk input (F 819–826, 1539–1545).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Strict.NormalizedAdjunction

open DGCat

variable {k : Type} [CommRing k] {C D : DGCat k} {F : DGFunctor C D}
  {G₀ G₁ : DGFunctor D C} (A : NormalizedAdjunction F G₀) (B : NormalizedAdjunction F G₁)

variable (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget G₀)
    ((Bimodule.diagonal C).restrictTarget G₁)) (y : D.Obj)

/-- Value of the independently specified cylinder on the old representer
(F 819–825). -/
def representerValue : (C.Hom (G₀.obj y) (G₁.obj y)).V :=
  (P.app (G₀.obj y) y).f (C.id _)

private theorem from_id (Q : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget G₀)
    ((Bimodule.diagonal C).restrictTarget G₁)) (x : C.Obj)
    (v : (C.Hom x (G₀.obj y)).V) : (Q.app x y).f v =
      C.compL _ _ _ (representerValue Q y) v :=
  (congrArg (Q.app x y).f (C.id_compL x (G₀.obj y) v)).symm.trans
    (Q.natural_right x (G₀.obj y) y (C.id _) v)

/-- One homotopy at the old representer gives the homotopy on every chain
out of an arbitrary free input. Precomposition with any source arrow commutes
with this formula by associativity (F 819–826, 843–852). -/
theorem counit_primitive_on_chains (t : (C.Hom (G₀.obj y) (G₁.obj y)).V)
    (ht : t ∈ (C.Hom (G₀.obj y) (G₁.obj y)).deg (-1) 0)
    (dt : (C.Hom _ _).d t =
      representerValue P y - (B.mate (G₀.obj y) y).f (A.counit y))
    (x : C.Obj) (v : (C.Hom x (G₀.obj y)).V) :
    (C.Hom x (G₁.obj y)).d (C.compL _ _ _ t v) + C.compL _ _ _ t ((C.Hom x (G₀.obj y)).d v) =
      (P.app x y).f v - ((A.changeBand B).app x y).f v := by
  have hs : (C.Hom _ _).sgn t = -t := by
    simpa only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
      one_smul] using (C.Hom _ _).sgn_deg (-1) 0 t ht
  have hmate : (B.mate _ y).f (A.counit y) = representerValue (A.changeBand B) y :=
    (A.changeBand_id B y).symm
  rw [C.d_compL, hs, dt, hmate, map_sub, LinearMap.sub_apply, map_neg,
    LinearMap.neg_apply, neg_add_cancel_right, ← from_id y P, ← from_id y (A.changeBand B)]

/-- In the homotopy-category marking the necessary and sufficient test is
equality of the two classes at the old representer (F 819–826, 1272–1283,
1539–1544). The primitive produced here is for a fixed second input. -/
theorem agrees_on_classes_iff :
    (∀ x, (P.app x y).mapH = ((A.changeBand B).app x y).mapH) ↔
      let z := (C.Hom (G₀.obj y) (G₀.obj y)).cls _ (C.id_closed _)
      (P.app _ y).mapH z = ((A.changeBand B).app _ y).mapH z := by
  constructor
  · exact fun h => LinearMap.congr_fun (h _) _
  · intro h x
    let old := G₀.obj y
    let newObj := G₁.obj y
    let diff := representerValue P y - representerValue (A.changeBand B) y
    have boundary : ∃ t, (C.Hom old newObj).d t = diff := (Submodule.Quotient.eq _).mp h
    have deg : diff ∈ (C.Hom old newObj).deg 0 0 :=
      ((C.Hom old newObj).deg 0 0).sub_mem ((P.app old y).deg_le 0 0 (C.id_deg old))
        (((A.changeBand B).app old y).deg_le 0 0 (C.id_deg old))
    obtain ⟨u, hu⟩ := boundary
    obtain ⟨t, ht, dt⟩ := (C.Hom old newObj).exists_primitive_of_mem_deg deg u hu
    apply LinearMap.ext
    intro v
    obtain ⟨c, hc, rfl⟩ := GComplex.exists_cls v
    rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
    apply GComplex.cls_eq_of_sub_eq_d _ _ _ (C.compL _ _ _ t c)
    have ht' := counit_primitive_on_chains A B P y t ht
      (dt.trans (congrArg (representerValue P y - ·) (A.changeBand_id B y))) x c
    have hc' : (C.Hom x (G₀.obj y)).d c = 0 := hc
    simpa only [hc', map_zero, add_zero] using ht'

/-- The signed test up to homotopy suffices for quasi-isomorphism on each
Hom of this kernel, including unreduced braid presentations (F 1539–1545). -/
theorem quasiIso_of_representer_class
    (h : let z := (C.Hom (G₀.obj y) (G₀.obj y)).cls _ (C.id_closed _)
         (P.app _ y).mapH z = ((A.changeBand B).app _ y).mapH z) (x : C.Obj) :
    (P.app x y).QuasiIso := by
  change Function.Bijective (P.app x y).mapH
  rw [(agrees_on_classes_iff A B P y).mpr h x]
  exact (A.changeBandIso B x y).hom.quasiIso_of_bijective
    ⟨(A.changeBandIso B x y).left_inv.injective, (A.changeBandIso B x y).right_inv.surjective⟩

end ExoticS4.Strict.NormalizedAdjunction
