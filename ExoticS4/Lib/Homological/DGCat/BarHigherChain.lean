/-
Higher endpoint equations extend past retained bar arrows (F l.1334–1354).
-/
module

public import ExoticS4.Lib.Strict.BarTransferSigns

/-! # Extending the shifted bar chain equations -/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.DGCat.BarHigher

variable {k : Type} [CommRing k] {C : DGCat k} {L L' : C.LeftModule}

/-- The input face followed by the operation on the shortened word (F l.1334–1337). -/
def faceInput (F : Operations L L') :
    ∀ n m c, (barT L n c).V →ₗ[k] (barT L' m c).V
  | 0, _, _ => 0
  | n + 1, m, c => entry F n m c ∘ₗ barFace L n c

/-- The difference of the two length-lowering contributions to the chain equation
in each retained length (F l.1334–1340). -/
def faceResidual (F : Operations L L') (n m : ℕ) (c : C.Obj) :
    (barT L n c).V →ₗ[k] (barT L' m c).V :=
  faceInput F n m c - barFace L' m c ∘ₗ entry F n (m + 1) c

private theorem mapStep_zero_map (o : Bool) {A B : C.Obj → GComplex k} (c : C.Obj) :
    mapStep o (fun a => (0 : (A a).V →ₗ[k] (B a).V)) c = 0 :=
  LinearMap.ext fun x => mapStep_zero o c x

private theorem residual_zero (F : Operations L L') (m : ℕ) (c : C.Obj) :
    faceResidual F 0 m c = 0 := by
  unfold faceResidual
  rw [entry_first_zero, LinearMap.comp_zero, sub_zero]
  rfl

private theorem step_face_residual {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (b' : ∀ c, (barStep C W' c).V →ₗ[k] (W' c).V)
    (c : C.Obj) (t : (barStep C (barStep C W) c).V) :
    mapStep false g c (barFaceStep C W b c t) -
        barFaceStep C W' b' c (mapStep false (mapStep false g) c t) =
      mapStep true (fun a => g a ∘ₗ b a - b' a ∘ₗ mapStep false g a) c t := by
  suffices he : mapStep false g c ∘ₗ barFaceStep C W b c -
      barFaceStep C W' b' c ∘ₗ mapStep false (mapStep false g) c =
        mapStep true (fun a => g a ∘ₗ b a - b' a ∘ₗ mapStep false g a) c from
    LinearMap.congr_fun he t
  refine barStep_ext fun a f x => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, mapStep_gen, barFaceStep_gen, map_sub,
    mapStep_mul, spar_false, spar_true, par_false, map_neg, LinearMap.neg_apply]
  abel

private theorem residual_step (F : Operations L L') (n m : ℕ) (c : C.Obj)
    (x : (barT L (n + 1) c).V) :
    faceResidual F (n + 1) (m + 1) c x = mapStep true (faceResidual F n m) c x := by
  suffices he : faceResidual F (n + 1) (m + 1) c = mapStep true (faceResidual F n m) c from
    LinearMap.congr_fun he x
  cases n with
  | zero =>
    have h : entry F 1 (m + 2) c = 0 := entry_above F 1 (m + 2) (by omega) c
    have hz : faceResidual F 0 m = 0 := funext (residual_zero F m)
    have hr : mapStep true (faceResidual F 0 m) c = 0 := by
      rw [hz]
      exact mapStep_zero_map true c
    rw [hr]
    simp only [faceResidual, faceInput, entry_first_zero, LinearMap.zero_comp,
      LinearMap.comp_zero, sub_zero, h]
  | succ n =>
    apply LinearMap.ext
    intro y
    exact step_face_residual (entry F n m) (barFace L n) (barFace L' m) c y

/-- The commutator equations in all retained lengths follow from their endpoint
equations. The extension uses the same Koszul sign as the bar differential
(F l.1283, 1334–1354). -/
theorem entry_chain (F : Operations L L')
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = endpointResidual F n c) :
    ∀ n m c, (barT L' m c).d ∘ₗ entry F n m c -
      entry F n m c ∘ₗ (barT L n c).d = faceResidual F n m c := by
  intro n m
  induction m generalizing n with
  | zero =>
    intro c
    cases n with
    | zero =>
      rw [entry_zero, residual_zero]
      exact sub_eq_zero.mpr (h₀ c)
    | succ n =>
      rw [entry_zero]
      have hr : faceResidual F (n + 1) 0 c = endpointResidual F n c := by
        simp only [faceResidual, faceInput, entry_zero, endpointResidual]
        rfl
      rw [hr]
      exact hstep n c
  | succ m ih =>
    intro c
    cases n with
    | zero => simp only [entry_first_zero, LinearMap.comp_zero, LinearMap.zero_comp, sub_zero,
        residual_zero]
    | succ n =>
      apply LinearMap.ext
      intro x
      have he : ∀ (b : C.Obj) (t : (barT L n b).V),
          (barT L' m b).d (entry F n m b t) - sg false • entry F n m b ((barT L n b).d t) =
            faceResidual F n m b t := by
        intro b t
        simpa only [LinearMap.sub_apply, LinearMap.comp_apply, sg_false, one_smul] using
          LinearMap.congr_fun (ih n b) t
      have ht := mapStep_d false (entry F n m) (faceResidual F n m) he c x
      simp only [sg_false, one_smul, Bool.not_false] at ht
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, entry_succ,
        residual_step]
      exact ht


open CoherentBar

/-- The internal differential and the sole length-lowering face of the left bar
(F l.1334–1337). -/
def leftColumns (L : C.LeftModule) (c : C.Obj) :
    ∀ n, (barT L n c).V →ₗ[k] Chains (fun m => barT L m c)
  | 0 => incl (fun m => barT L m c) 0 ∘ₗ (barT L 0 c).d
  | n + 1 => incl (fun m => barT L m c) (n + 1) ∘ₗ (barT L (n + 1) c).d +
      incl (fun m => barT L m c) n ∘ₗ barFace L n c

private theorem leftColumns_lower (L : C.LeftModule) (c : C.Obj) :
    ∀ n x, leftColumns L c n x ∈ length (fun m => barT L m c) n
  | 0, _ => incl_mem_length _ le_rfl _
  | n + 1, _ => add_mem (incl_mem_length _ le_rfl _) (incl_mem_length _ (Nat.le_succ n) _)

private theorem leftColumns_square (L : C.LeftModule) (c : C.Obj) :
    ∀ n x, extend (leftColumns L c) (leftColumns L c n x) = 0
  | 0, x => by
    change extend (leftColumns L c) (incl (fun m => barT L m c) 0 ((barT L 0 c).d x)) = 0
    rw [extend_incl]
    change incl (fun m => barT L m c) 0 ((barT L 0 c).d ((barT L 0 c).d x)) = 0
    rw [(barT L 0 c).d_d, map_zero]
  | n + 1, x => by
    let A := fun m => barT L m c
    change extend (leftColumns L c)
      (incl A (n + 1) ((A (n + 1)).d x) + incl A n (barFace L n c x)) = 0
    rw [map_add, extend_incl, extend_incl]
    have ha := barFace_anti L n c x
    cases n with
    | zero =>
      change (incl A 1 ((A 1).d ((A 1).d x)) + incl A 0 (barFace L 0 c ((A 1).d x))) +
        incl A 0 ((A 0).d (barFace L 0 c x)) = 0
      rw [(A 1).d_d, map_zero, zero_add, ← map_add, ha, add_neg_cancel, map_zero]
    | succ n =>
      change (incl A (n + 2) ((A (n + 2)).d ((A (n + 2)).d x)) +
        incl A (n + 1) (barFace L (n + 1) c ((A (n + 2)).d x))) +
        (incl A (n + 1) ((A (n + 1)).d (barFace L (n + 1) c x)) +
          incl A n (barFace L n c (barFace L (n + 1) c x))) = 0
      rw [(A (n + 2)).d_d, barFace_sq L n c x, map_zero, map_zero,
        zero_add, add_zero, ← map_add, ha, add_neg_cancel, map_zero]

/-- The left bar at its terminal object, packaged as a coherent differential
(F l.1334–1337). -/
def leftData (L : C.LeftModule) (c : C.Obj) : Data (fun m => barT L m c) where
  column := leftColumns L c
  lower := leftColumns_lower L c
  degree
    | 0, h, q, x, hx => incl_mem_deg _ _ ((barT L 0 c).d_deg h q x hx)
    | n + 1, h, q, x, hx => add_mem
        (incl_mem_deg _ _ ((barT L (n + 1) c).d_deg h q x hx))
        (incl_mem_deg _ _ (barFace_deg L n c h q x hx))
  internal
    | 0, x => proj_incl _ _ _
    | n + 1, x => by
      change proj (fun m => barT L m c) (n + 1) (incl (fun m => barT L m c) (n + 1)
        ((barT L (n + 1) c).d x) + incl (fun m => barT L m c) n (barFace L n c x)) = _
      rw [map_add, proj_incl, proj_incl_ne _ (by omega), add_zero]
  square n x :=
    (extend_on_length (leftColumns L c) n (leftColumns_lower L c n x)).symm.trans
      (leftColumns_square L c n x)

private theorem left_proj_d (L : C.LeftModule) (c : C.Obj) (m : ℕ)
    (x : Chains (fun n => barT L n c)) :
    proj (fun n => barT L n c) m ((leftData L c).differential x) =
      (barT L m c).d (proj (fun n => barT L n c) m x) +
      barFace L m c (proj (fun n => barT L n c) (m + 1) x) := by
  let A := fun n => barT L n c
  suffices he : proj A m ∘ₗ (leftData L c).differential =
      (A m).d ∘ₗ proj A m + barFace L m c ∘ₗ proj A (m + 1) from LinearMap.congr_fun he x
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro y
  change proj A m ((leftData L c).differential (incl A n y)) =
    (A m).d (proj A m (incl A n y)) + barFace L m c (proj A (m + 1) (incl A n y))
  rw [(leftData L c).differential_incl]
  cases n with
  | zero =>
    change proj A m (incl A 0 ((A 0).d y)) = _
    rw [proj_incl_ne _ (by omega : 0 ≠ m + 1), map_zero, add_zero]
    by_cases he : m = 0
    · subst m; simp only [proj_incl]
    · simp only [proj_incl_ne _ (Ne.symm he), map_zero]
  | succ n =>
    change proj A m (incl A (n + 1) ((A (n + 1)).d y) + incl A n (barFace L n c y)) = _
    rw [map_add]
    by_cases he : m = n
    · subst m
      rw [proj_incl_ne _ (by omega : n + 1 ≠ n), proj_incl, proj_incl_ne _ (by omega : n + 1 ≠ n),
        proj_incl, map_zero, zero_add]
    · rw [proj_incl_ne _ (Ne.symm he), add_zero, proj_incl_ne _ (by omega : n + 1 ≠ m + 1),
        map_zero, add_zero]
      by_cases he' : m = n + 1
      · subst m; simp only [proj_incl]
      · simp only [proj_incl_ne _ (Ne.symm he'), map_zero]

/-- A degree-zero endpoint operation satisfying the equations in arity zero
and in the endpoint projection induces a coherent map on the actual shifted
left bar (F l.1334–1354). -/
def leftCoherentMap (F : Operations L L') (hF : DegreeZero F)
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = endpointResidual F n c)
    (c : C.Obj) : Map (leftData L c) (leftData L' c) := by
  let A := fun n => barT L n c
  let B := fun n => barT L' n c
  let S := leftData L c
  let T := leftData L' c
  let f : GComplex.Hom S.complex T.complex :=
    { f := realize F c
      deg_le := fun h q => by
        apply GComplex.sum_deg_le
        intro n x hx
        change realize F c (GComplex.sumIncl A n x) ∈ (GComplex.sum ℕ B).deg h q
        rw [← incl_sumIncl, realize, extend_incl]
        simpa only [add_zero] using assemble_degree (fun k m => entry F k m c) 0
          (fun k m h q x hx => by
            simpa only [add_zero] using entry_degree F hF k m c h q x hx) n hx
      comm := by
        apply DirectSum.linearMap_ext
        intro n
        apply LinearMap.ext
        intro x
        apply DirectSum.ext_component k
        intro m
        change proj B m (realize F c (S.differential (incl A n x))) =
          proj B m (T.differential (realize F c (incl A n x)))
        rw [S.differential_incl, left_proj_d, realize_component, realize_component]
        have he := LinearMap.congr_fun (entry_chain F h₀ hstep n m c) x
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, faceResidual] at he
        cases n with
        | zero =>
          change proj B m (realize F c (incl A 0 ((A 0).d x))) = _
          rw [realize_component]
          change _ - _ = 0 - barFace L' m c (entry F 0 (m + 1) c x) at he
          have hh := (sub_eq_sub_iff_add_eq_add.mp he).symm
          rw [zero_add] at hh
          exact hh
        | succ n =>
          change proj B m (realize F c (incl A (n + 1) ((A (n + 1)).d x) +
            incl A n (barFace L n c x))) = _
          rw [map_add, map_add, realize_component, realize_component]
          change _ - _ = entry F n m c (barFace L n c x) -
            barFace L' m c (entry F (n + 1) (m + 1) c x) at he
          rw [add_comm (entry F (n + 1) m c ((A (n + 1)).d x))]
          exact (sub_eq_sub_iff_add_eq_add.mp he).symm }
  exact Map.ofHom f fun n x hx => realize_preserves F c n hx

/-- The coherent map uses the original realization in all retained lengths
(F l.1334–1354). -/
theorem leftCoherentMap_f (F : Operations L L') (hF : DegreeZero F)
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = endpointResidual F n c) (c : C.Obj) :
    (leftCoherentMap F hF h₀ hstep c).chainMap.f = realize F c := by
  unfold leftCoherentMap
  exact CoherentBar.Map.ofHom_chainMap_f _ _

end ExoticS4.DGCat.BarHigher
