module

public import ExoticS4.Lib.Homological.DGCat.WidthProductBar
public import ExoticS4.Lib.Homological.TensorEndNilpotence

/-!
# The product at the opposite exterior end of the old bar

For a contravariant cap, the Hom incident to the new generator is at the end
of the iterated bar tail. The even product action can have nonzero bidegree.
Use the field Künneth isomorphism at each intervening arrow (X 2238–2242).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open GComplex TensorProduct DirectSum

variable {k : Type} [Field k] {C : DGCat k}

open Classical in
private theorem sumTensor_torsion {I : Type} (A B : I → GComplex k)
    (g : ∀ i, Module.End k (B i).V) (gc : ∀ i x, g i ((B i).d x) = (B i).d (g i x))
    (kill : ∀ i z, ∃ m : ℕ, (mapTotalH (g i) (gc i) ^ m) z = 0)
    (u : Module.End k (GComplex.sum I (fun i => (A i).tensor (B i))).V)
    (uc : ∀ z, u ((GComplex.sum I (fun i => (A i).tensor (B i))).d z) =
      (GComplex.sum I (fun i => (A i).tensor (B i))).d (u z))
    (act : ∀ i a b, u ((sumInclHom (fun j => (A j).tensor (B j)) i).f (a ⊗ₜ b)) =
      (sumInclHom (fun j => (A j).tensor (B j)) i).f (a ⊗ₜ g i b)) (z) :
    ∃ m : ℕ, (mapTotalH u uc ^ m) z = 0 := by
  classical
  let T i := (A i).tensor (B i)
  let H i := (A i).H ⊗[k] (B i).H
  let c i : Module.End k (H i) := TensorProduct.map LinearMap.id (mapTotalH (g i) (gc i))
  let e := DirectSum.congrLinearEquiv (fun i => kunneth (A i) (B i)) ≪≫ₗ sumCohomology T
  have eval (i : I) (y : H i) : e (DirectSum.lof k I H i y) =
      (sumInclHom T i).mapH (kunneth (A i) (B i) y) :=
    sumCohomology_congr_lof T (fun j => kunneth (A j) (B j)) i y
  apply locallyNilpotent_of_semiconj e.toLinearMap e.surjective (f := DirectSum.lmap c) _ _ z
  · intro t
    refine DirectSum.induction_on t (by simp) ?_ ?_
    · intro i w
      change e (DirectSum.lmap c (DirectSum.lof k I H i w)) =
        mapTotalH u uc (e (DirectSum.lof k I H i w))
      rw [DirectSum.lmap_lof, eval, eval]
      refine TensorProduct.inductionOn w ?_ ?_
      · intro a b
        obtain ⟨a, ha, rfl⟩ := GComplex.exists_cls a
        obtain ⟨b, hb, rfl⟩ := GComplex.exists_cls b
        have tensor : c i ((A i).cls a ha ⊗ₜ[k] (B i).cls b hb) =
            (A i).cls a ha ⊗ₜ[k] (B i).cls (g i b) (map_closed_of_comm _ (gc i) hb) :=
          (TensorProduct.map_tmul LinearMap.id (mapTotalH (g i) (gc i)) _ _).trans
            (congrArg ((A i).cls a ha ⊗ₜ[k] ·) (mapTotalH_cls _ _ _ _))
        have word (y : (B i).V) (hy : (B i).d y = 0) :
            (sumInclHom T i).mapH (kunneth (A i) (B i) ((A i).cls a ha ⊗ₜ[k] (B i).cls y hy)) =
              (sum I T).cls ((sumInclHom T i).f (a ⊗ₜ[k] y))
                ((sumInclHom T i).map_closed (tensor_closed ha hy)) :=
          (congrArg (sumInclHom T i).mapH (kunnethMap_cls (A i) (B i) ha hy)).trans
            ((sumInclHom T i).mapH_cls _ _)
        rw [tensor, word, word, mapTotalH_cls]
        exact cls_congr _ _ _ (act i a b).symm
      · intro a b ha hb
        simp only [map_add, ha, hb]
    · intro a b ha hb
      simpa only [map_add] using congrArg₂ (· + ·) ha hb
  · exact directSum_lmap_locallyNilpotent c fun i => tensorMap_locallyNilpotent _ _ (.inr (kill i))

variable (M : C.RightModule) (L : C.LeftModule)
    (f : ∀ a, Module.End k (L.obj a).V) (fc : ∀ a x, f a ((L.obj a).d x) = (L.obj a).d (f a x))

include fc in
private theorem tail_comm (s : ℕ) (a : C.Obj) (x : (barT L s a).V) :
    mapT false f s a ((barT L s a).d x) = (barT L s a).d (mapT false f s a x) := by
  have h := mapT_d false f (fun _ => 0) (fun c y => by simp [fc c y]) s a x
  symm
  apply sub_eq_zero.mp
  simpa only [sg_false, one_smul, Bool.not_false, mapT_zero] using h

open Classical in
private theorem tail_torsion (kill : ∀ a z, ∃ r : ℕ, (mapTotalH (f a) (fc a) ^ r) z = 0) :
    ∀ s a z, ∃ r : ℕ, (mapTotalH (mapT false f s a) (tail_comm L f fc s a) ^ r) z = 0
  | 0, a, z => kill a z
  | s + 1, a, z =>
    sumTensor_torsion (fun b => (C.Hom b a).shift) (barT L s) (mapT false f s)
      (tail_comm L f fc s) (tail_torsion kill s) _ (tail_comm L f fc (s + 1) a)
      (fun b u v => mapStep_gen false (mapT false f s) a b u v) z

/-- A closed even action on the final incident Hom annihilates each class
of the old bar by a power whenever it does so objectwise. This orientation
allows an arbitrary right cap and all higher bar lengths (X 2238–2242). -/
theorem barMapLast_torsion
    (bc : ∀ x, barMapV false M f ((barTensor M L).d x) = (barTensor M L).d (barMapV false M f x))
    (kill : ∀ a z, ∃ r : ℕ, (mapTotalH (f a) (fc a) ^ r) z = 0) (ξ : (barTensor M L).H) :
    ∃ r : ℕ, (mapTotalH (barMapV false M f) bc ^ r) ξ = 0 := by
  let g := barMapV false M f
  have len : PreservesLengthLinear M L g := fun s _ hz => barLength_le M L s
    ((barLength M L s).comap g) (fun t ht x => show g (barLayerIncl M L t x) ∈ barLength M L s from
      (barMapV_incl false M f t x).symm ▸ barLayerIncl_mem_length M L ht _) hz
  apply barTotalH_torsion_of_layers M L g len bc _ ξ
  intro s η
  apply sumTensor_torsion M.obj (barT L s) (mapT false f s) (tail_comm L f fc s)
    (tail_torsion L f fc kill s) _ _ _ η
  intro a m t
  exact ((congrArg (barLayerProj M L s) (barMapV_incl false M f s _)).trans
    (barLayerProj_incl M L s _)).trans (mapLayerW_gen false M _ a m t)

/-- Right multiplication by a closed exterior arrow commutes with the differential. -/
theorem RightModule.closedAction_comm {D : DGCat k} (N : D.RightModule) (x : D.Obj)
    (g : (D.Hom x x).V) (closed : (D.Hom x x).d g = 0) (z : (N.obj x).V) :
    (N.actR x x).flip g ((N.obj x).d z) = (N.obj x).d ((N.actR x x).flip g z) := by
  rw [LinearMap.flip_apply, LinearMap.flip_apply, N.d_actR, closed, map_zero, add_zero]

/-- With the mixed Hom at the last end, composition at the new vertex gives
the actual chain lift. The opposite coefficient is unrestricted (X 2238–2242). -/
theorem barActR_torsion {D : DGCat k} (P : Strict.Bimodule D C)
    (x : D.Obj) (g : (D.Hom x x).V) (closed : (D.Hom x x).d g = 0)
    (kill : ∀ c z, ∃ r : ℕ, (mapTotalH (((P.right c).actR x x).flip g)
      ((P.right c).closedAction_comm x g closed) ^ r) z = 0)
    (ξ : (barTensor M (P.left x)).H) :
    ∃ r : ℕ, (mapTotalH ((P.barActR M x x).flip g) (fun z => by
      simpa only [LinearMap.flip_apply, closed, map_zero, add_zero] using
        (P.d_barActR M x x z g).symm) ^ r) ξ = 0 := by
  let N := P.left x
  let f := fun c => ((P.right c).actR x x).flip g
  let b := barMapV false M (L := N) (L' := N) f
  have action (z : (barTensor M N).V) : (P.barActR M x x).flip g z = b z :=
    P.barActR_apply M x x z g
  have hc (z : (barTensor M N).V) :
      (P.barActR M x x).flip g ((barTensor M N).d z) =
        (barTensor M N).d ((P.barActR M x x).flip g z) := by
    simpa only [LinearMap.flip_apply, closed, map_zero, add_zero] using (P.d_barActR M x x z g).symm
  have bc (z) := (action ((barTensor M N).d z)).symm.trans
    ((hc z).trans (congrArg (barTensor M N).d (action z)))
  have eqn : mapTotalH ((P.barActR M x x).flip g) hc = mapTotalH b bc :=
    LinearMap.ext fun η =>
      let ⟨z, hz, he⟩ := (barTensor M N).exists_cls η
      he ▸ (mapTotalH_cls _ _ _ _).trans
        ((cls_congr _ _ _ (action z)).trans (mapTotalH_cls _ _ _ _).symm)
  rw [eqn]
  exact barMapLast_torsion M N f (fun c => (P.right c).closedAction_comm x g closed) bc kill ξ

end ExoticS4.DGCat
