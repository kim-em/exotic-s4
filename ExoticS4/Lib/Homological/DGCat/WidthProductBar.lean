module

public import ExoticS4.Lib.Homological.DGCat.CohomologyBarFaces
public import ExoticS4.Lib.Homological.DGCat.TensorLeftCone

/-!
# Torsion of the bar through old objects

A product of even leading coefficients shifts the two gradings. Act at the
outside end of the bar. If every class of each incident old Hom is killed by
a power, the same is true of each class of the whole derived bar, for an
arbitrary coefficient at the opposite end (X 2238–2242, RT-F11 round three).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open GComplex TensorProduct

variable {k : Type} [Field k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

private theorem lower_of_torsion (f : Module.End k (barTensor M L).V)
    (hf : PreservesLengthLinear M L f) (hc : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x))
    (n : ℕ) (kill : ∀ η, ∃ j : ℕ, (barPageOneMap M L f hf hc n ^ j) η = 0)
    {ξ : (barTensor M L).H} (hξ : ξ ∈ barLengthH M L n) :
    ∃ j : ℕ, (mapTotalH f hc ^ j) ξ ∈ barLengthBelowH M L n :=
  let ⟨⟨x, hz⟩, hx, he⟩ := hξ
  let top := barLayerProj M L n
  let η := (barLayer M L n).cls (top x) (barLayerProj_closed M L n hx hz)
  let ⟨j, hj⟩ := kill η
  have len : ∀ r : ℕ, (f ^ r) x ∈ barLength M L n :=
    Nat.rec (by simpa using hx) (fun r h => by
      simpa only [pow_succ', mul_apply_eq_comp] using hf n _ h)
  have closed : ∀ r : ℕ, (barTensor M L).d ((f ^ r) x) = 0 :=
    Nat.rec (by simpa only [pow_zero, one_apply_eq_self] using
      (show (barTensor M L).d x = 0 from hz)) (fun r h =>
        by simpa only [pow_succ', mul_apply_eq_comp] using (map_closed_of_comm f hc h))
  have cls : ∀ r : ℕ, (mapTotalH f hc ^ r) ξ = (barTensor M L).cls ((f ^ r) x) (closed r) :=
    Nat.rec (by simpa only [pow_zero, one_apply_eq_self] using
      (show ξ = (barTensor M L).cls x hz from he.symm)) (fun r h =>
        by simp only [pow_succ', mul_apply_eq_comp, h, mapTotalH_cls])
  have cap : ∀ r : ℕ, (barPageOneMap M L f hf hc n ^ r) η =
      (barLayer M L n).cls (top ((f ^ r) x)) (barLayerProj_closed M L n (len r) (closed r)) :=
    Nat.rec (by simp [η]) (fun r ih => by
      simp only [pow_succ', mul_apply_eq_comp, ih]
      exact cls_congr _ _ _ (barLayerProj_mapLinear M L f hf n (len r)).symm)
  ⟨j, cls j ▸ barClass_mem_below_of_top_zero M L n (len j) (closed j) ((cap j).symm.trans hj)⟩

/-- Local nilpotence on the length layers implies local nilpotence on total
cohomology, including for even operations of nonzero bidegree (F 3039–3048). -/
theorem barTotalH_torsion_of_layers (f : Module.End k (barTensor M L).V)
    (hf : PreservesLengthLinear M L f) (hc : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x))
    (kill : ∀ n η, ∃ j : ℕ, (barPageOneMap M L f hf hc n ^ j) η = 0) (ξ : (barTensor M L).H) :
    ∃ j : ℕ, (mapTotalH f hc ^ j) ξ = 0 :=
  have allStages : ∀ n ζ, ζ ∈ barLengthH M L n → ∃ j : ℕ, (mapTotalH f hc ^ j) ζ = 0 :=
    Nat.rec (fun _ h => by simpa only [barLengthBelowH_zero, Submodule.mem_bot] using
      (lower_of_torsion M L f hf hc 0 (kill 0) h))
      (fun n ih ζ h =>
        let ⟨j, hj⟩ := lower_of_torsion M L f hf hc (n + 1) (kill _) h
        let ⟨r, hr⟩ := ih _ (barLengthBelowH_succ M L n ▸ hj)
        ⟨r + j, by simpa only [pow_add, mul_apply_eq_comp] using hr⟩)
  let ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
  allStages n ξ hn

private theorem layer_torsion (n : ℕ) (g : ∀ a, Module.End k (M.obj a).H)
    (u : Module.End k (barLayer M L n).H)
    (hw : ∀ a m t,
      u (barLayerCohomology M L n (layerGen M.cohomology (barT L.cohomology n) a m t)) =
      barLayerCohomology M L n (layerGen M.cohomology (barT L.cohomology n) a (g a m) t))
    (kill : ∀ a μ, ∃ r : ℕ, (g a ^ r) μ = 0) (η : (barLayer M L n).H) :
    ∃ r : ℕ, (u ^ r) η = 0 := by
  classical
  let e := barLayerCohomology M L n
  let T : Submodule k (barLayer M L n).H :=
    { carrier := {z | ∃ r : ℕ, (u ^ r) z = 0}
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := fun ⟨r, hr⟩ ⟨s, hs⟩ => ⟨max r s, (map_add _ _ _).trans
        (by simp only [Module.End.pow_map_zero_of_le (le_max_left r s) hr,
          Module.End.pow_map_zero_of_le (le_max_right r s) hs, zero_add])⟩
      smul_mem' := fun c _ ⟨r, hr⟩ => ⟨r, by simp only [map_smul, hr, smul_zero]⟩ }
  have pure (a : C.Obj) (m : (M.obj a).H) (t : (barT L.cohomology n a).V) :
      e (layerGen M.cohomology (barT L.cohomology n) a m t) ∈ T :=
    let word := e.toLinearMap.comp ((layerGen M.cohomology (barT L.cohomology n) a).flip t)
    have iter : ∀ r : ℕ, (u ^ r) (word m) = word ((g a ^ r) m) :=
      Nat.rec rfl (fun r h => by simpa only [pow_succ', mul_apply_eq_comp, h] using
        (show u (word ((g a ^ r) m)) = word (g a ((g a ^ r) m)) from hw a ((g a ^ r) m) t))
    let ⟨r, hr⟩ := kill a m
    ⟨r, (iter r).trans ((congrArg word hr).trans word.map_zero)⟩
  have quotient : T.mkQ.comp e.toLinearMap = 0 := layerW_ext fun a m t =>
    (Submodule.Quotient.mk_eq_zero T).2 (pure a m t)
  exact (Submodule.Quotient.mk_eq_zero T).1
    (e.apply_symm_apply η ▸ LinearMap.congr_fun quotient (e.symm η))

/-- On an actual old-object bar, a locally nilpotent first-factor action
kills total cohomology after inverting that operation. The other cap is
unrestricted, and the exponent can depend on every choice of old vertex and
cycle. The chain lift can shift the gradings (X 2238–2242). -/
theorem barMapFirst_torsion (f : ∀ a, Module.End k (M.obj a).V)
    (fc : ∀ a x, f a ((M.obj a).d x) = (M.obj a).d (f a x))
    (bc : ∀ x, barMapFirst f L ((barTensor M L).d x) = (barTensor M L).d (barMapFirst f L x))
    (kill : ∀ a μ, ∃ r : ℕ, (mapTotalH (f a) (fc a) ^ r) μ = 0) (ξ : (barTensor M L).H) :
    ∃ j : ℕ, (mapTotalH (barMapFirst f L) bc ^ j) ξ = 0 :=
  let g := barMapFirst f L
  have len : PreservesLengthLinear M L g := fun s _ hz => barLength_le M L s
    ((barLength M L s).comap g) (fun t ht x => show g (barLayerIncl M L t x) ∈ barLength M L s from
      (barMapFirst_incl f L t x).symm ▸ barLayerIncl_mem_length M L ht _) hz
  have top (n : ℕ) (z : (barLayer M L n).V) :
      barTopLinear M L g n z = mapFirstLayerW f (barT L n) z :=
    (congrArg (barLayerProj M L n) (barMapFirst_incl f L n z)).trans (barLayerProj_incl M L n _)
  barTotalH_torsion_of_layers M L g len bc (fun n => layer_torsion M L n
    (fun a => mapTotalH (f a) (fc a)) _ (fun a μ t =>
      let ⟨m, hm, hμ⟩ := (M.obj a).exists_cls μ
      let ⟨v, hv, ht⟩ := (barT L n a).exists_cls (barTCohomology L n a t)
      have ht' := (congrArg (barTCohomology L n a).symm ht).trans (LinearEquiv.symm_apply_apply _ t)
      hμ ▸ ht' ▸ (by
        rw [barLayerCohomology_gen M L n a m hm v hv, mapTotalH_cls,
          barLayerCohomology_gen M L n a (f a m) (map_closed_of_comm _ (fc a) hm) v hv]
        exact cls_congr _ _ _ ((top n _).trans (mapFirstLayerW_gen f _ a m v)))) kill) ξ

/-- A closed even exterior arrow commutes with the differential, also in shifted degree. -/
theorem LeftModule.evenAction_comm {D : DGCat k} (N : D.LeftModule) (x : D.Obj)
    (g : (D.Hom x x).V) (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g) :
    ∀ z, N.actL x x g ((N.obj x).d z) = (N.obj x).d (N.actL x x g z) := fun z => by
  rw [N.d_actL, closed, even, map_zero, LinearMap.zero_apply, zero_add]

/-- The action of a closed even arrow at the exterior end of the old-object bar
is locally nilpotent on cohomology as soon as it is so on each incident factor.
Taking the graph bimodule of the old inclusion uses the actual mixed Homs. The
dg module law supplies chain compatibility (X 2238–2242, RT-F11 round three). -/
theorem tensorLeft_even_torsion {D : DGCat k} (P : Strict.Bimodule C D)
    (x : D.Obj) (g : (D.Hom x x).V) (closed : (D.Hom x x).d g = 0) (even : (D.Hom x x).sgn g = g)
    (kill : ∀ c μ, ∃ r : ℕ, (mapTotalH ((P.left c).actL x x g)
      (LeftModule.evenAction_comm (P.left c) x g closed even) ^ r) μ = 0)
    (ξ : ((P.tensorLeft L).obj x).H) :
    ∃ r : ℕ, (mapTotalH ((P.tensorLeft L).actL x x g)
      (LeftModule.evenAction_comm (P.tensorLeft L) x g closed even) ^ r) ξ = 0 := by
  let f := fun c => (P.left c).actL x x g
  have eqn : (P.tensorLeft L).actL x x g = barMapFirst f L :=
    LinearMap.ext (P.tensorLeft_actL L x x g)
  have comm : ∀ z, barMapFirst f L ((barTensor (P.right x) L).d z) =
      (barTensor (P.right x) L).d (barMapFirst f L z) := fun z =>
    (congrArg (fun v => v ((barTensor (P.right x) L).d z)) eqn.symm).trans
      ((LeftModule.evenAction_comm (P.tensorLeft L) x g closed even z).trans
        (congrArg (barTensor (P.right x) L).d (LinearMap.congr_fun eqn z)))
  have same : mapTotalH ((P.tensorLeft L).actL x x g)
      (LeftModule.evenAction_comm (P.tensorLeft L) x g closed even) =
        mapTotalH (barMapFirst f L) comm :=
    LinearMap.ext fun η =>
      let ⟨z, hz, he⟩ := ((P.tensorLeft L).obj x).exists_cls η
      he ▸ (mapTotalH_cls _ _ _ _).trans
        ((cls_congr _ _ _ (LinearMap.congr_fun eqn z)).trans (mapTotalH_cls _ _ _ _).symm)
  rw [same]
  exact barMapFirst_torsion (P.right x) L f
    (fun c => LeftModule.evenAction_comm (P.left c) x g closed even) comm kill ξ

end ExoticS4.DGCat
