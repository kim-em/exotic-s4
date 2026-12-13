/-
Direct comparison between strict normalized cyclic Hochschild chains (`Strict.Trace.complex`)
and the annular matching cut models (`Gl2.Annular.normalizedComplex`, `MatchingFoamCut`,
`MatchingFoamConcentration`), together with binary Eilenberg–Zilber transport via
`Strict.Trace.ezDeformationRetract` (paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130).
-/

import ExoticS4.Lib.Annular.MatchingFoamCut
import ExoticS4.Lib.Strict.TraceAlexanderWhitney
import ExoticS4.Lib.Strict.TracePushforward
import ExoticS4.Paper.PlanarHom.MatchingFoamConcentration

/-!
# Strict diagonal trace comparison for matching disk and foam categories

For a dg category `C` whose Hom complexes are concentrated in homological degree `0` with zero
differential and nonnegative quantum grading, reversing the bar letters with the sign
`(-1)^{n(n-1)/2}` defines a strict bigraded chain isomorphism between
`Strict.Trace.rawComplex (Bimodule.diagonal C)` and `Hochschild.Unreduced.complex C` over any
commutative ring `k`. When `C` also satisfies `Hochschild.Unreduced.ScalarWeightZero C`, the
scalar-identity normalization kernel coincides with `Hochschild.Unreduced.degenerates C`, so the
isomorphism descends to a strict bigraded chain isomorphism between
`Strict.Trace.complex (Bimodule.diagonal C)` and `Hochschild.Unreduced.relativeComplex C`.

Specializing to `matchingDisk hT r` and transporting along the mutually inverse dg functors
`noncrossingDGComparison P hT r` and `fromArcDGOn P hT (Matching.toArc P k r)` yields:
1. Strict bigraded chain isomorphisms `strictMatchingTraceComparison` and
   `strictFoamTraceComparison` into `Gl2.Annular.normalizedComplex hT r` (over any commutative
   ring `k`), intertwining `Strict.Trace.insertZero` on matching identities with the matching
   identity basis of `normalizedComplex hT r`.
2. Proposition 7.2(1) support (`CohHLE 0`, `CohGE 0`), concentration on `δ = 0`
   (`Hdeg h q = ⊥` for `h + q = 0`, `h ≠ 0`), Catalan rank (`catalan m`) in bidegree `(0, 0)`,
   and `AnnularCutModel` instances for both
   `Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))` and
   `Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` over any field `k`
   with `hT : Transcendental k P.teeVal` (paper X, lines 3980–4012).
3. Binary external-product transport via `Strict.Trace.ezDeformationRetract` (paper X,
   lines 4115–4130), giving `CohHLE 0`, `CohGE 0`, `δ = 0` concentration, Catalan-product rank
   `catalan m₁ * catalan m₂`, and length-zero identity spanning for the external product of two
   matching foam or matching disk diagonal bimodules, as well as the multi-track tensor product
   comparison with `PlanarHom.trackTensor`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Annular

open TensorProduct DirectSum DGCat Strict Hochschild Hochschild.Unreduced Tangle.MatchingModel

/-! ### Section 1: Strict diagonal trace and unreduced/relative Hochschild isomorphism -/

section StrictHochschildIso

variable {k : Type} [CommRing k]

/-- A dg category whose Hom complexes have zero differential and are supported in homological
degree `0` and nonnegative quantum weights. -/
private structure ZeroDegNonneg (C : DGCat k) : Prop where
  d_eq_zero : ∀ a b : C.Obj, (C.Hom a b).d = 0
  deg_h_zero : ∀ (a b : C.Obj) (h q : ℤ), h ≠ 0 → (C.Hom a b).deg h q = ⊥
  deg_q_nonneg : ∀ (a b : C.Obj) (q : ℤ), q < 0 → (C.Hom a b).deg 0 q = ⊥

private theorem ZeroDegNonneg.sgn_eq_id {C : DGCat k} (hC : ZeroDegNonneg C) (a b : C.Obj)
    (f : (C.Hom a b).V) : (C.Hom a b).sgn f = f := by
  suffices h : (C.Hom a b).sgn = LinearMap.id from LinearMap.congr_fun h f
  refine (C.Hom a b).hom_ext fun h q x hx => ?_
  by_cases hh : h = 0
  · subst hh
    rw [(C.Hom a b).sgn_deg 0 q x hx, Int.negOnePow_zero, Units.val_one, one_smul,
      LinearMap.id_apply]
  · rw [hC.deg_h_zero a b h q hh, Submodule.mem_bot] at hx
    rw [hx, map_zero, LinearMap.id_apply]

/-- Reversal sign `(-1)^{n(n-1)/2}` matching the cyclic bar boundary conventions. -/
private def revSign : ℕ → ℤ
  | 0 => 1
  | n + 1 => (Int.negOnePow (n : ℤ) : ℤ) * revSign n

private theorem revSign_mul_self (n : ℕ) : revSign n * revSign n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [revSign]
    have hsq : ((Int.negOnePow (n : ℤ) : ℤ) * (Int.negOnePow (n : ℤ) : ℤ)) = 1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul,
        Int.negOnePow_even _ (even_two_mul _), Units.val_one]
    calc
      ((Int.negOnePow (n : ℤ) : ℤ) * revSign n) * ((Int.negOnePow (n : ℤ) : ℤ) * revSign n)
        = ((Int.negOnePow (n : ℤ) : ℤ) * (Int.negOnePow (n : ℤ) : ℤ)) *
            (revSign n * revSign n) := by ring
      _ = 1 := by rw [hsq, ih, mul_one]

private theorem negOnePow_mul_revSign_succ (n : ℕ) :
    (Int.negOnePow (n : ℤ) : ℤ) * revSign (n + 1) = revSign n := by
  simp only [revSign]
  have hsq : ((Int.negOnePow (n : ℤ) : ℤ) * (Int.negOnePow (n : ℤ) : ℤ)) = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul,
      Int.negOnePow_even _ (even_two_mul _), Units.val_one]
  calc
    (Int.negOnePow (n : ℤ) : ℤ) * ((Int.negOnePow (n : ℤ) : ℤ) * revSign n)
      = ((Int.negOnePow (n : ℤ) : ℤ) * (Int.negOnePow (n : ℤ) : ℤ)) * revSign n := by ring
    _ = revSign n := by rw [hsq, one_mul]

/-- Linear extension of a weight-additive, scalar-linear function on homogeneous `Arrow`s
to the full Hom module `(C.Hom a b).V`. -/
private def homExtend {C : DGCat k} (_hC : ZeroDegNonneg C) (a b : C.Obj)
    {W : Type} [AddCommGroup W] [Module k W]
    (Φ : Arrow C a b → W)
    (hadd : ∀ (f g : Arrow C a b) (hq : f.weight = g.weight), Φ (f.add g hq) = Φ f + Φ g)
    (hsmul : ∀ (r : k) (f : Arrow C a b), Φ (f.smul r) = r • Φ f) :
    (C.Hom a b).V →ₗ[k] W :=
  (DirectSum.toModule k (ℤ × ℤ) W fun p =>
    if hp : p.1 = 0 ∧ 0 ≤ p.2 then
      let mkArrow (x : (C.Hom a b).deg p.1 p.2) : Arrow C a b :=
        ⟨p.2.toNat, x.val, by
          have hcast : ((p.2.toNat : ℕ) : ℤ) = p.2 := Int.toNat_of_nonneg hp.2
          rw [hcast, ← hp.1]
          exact x.property⟩
      { toFun := fun x => Φ (mkArrow x)
        map_add' := fun x y => by
          have hEq : mkArrow (x + y) = (mkArrow x).add (mkArrow y) rfl :=
            Arrow.ext rfl rfl
          rw [hEq, hadd]
        map_smul' := fun r x => by
          have hEq : mkArrow (r • x) = (mkArrow x).smul r :=
            Arrow.ext rfl rfl
          rw [hEq, hsmul, RingHom.id_apply] }
    else 0) ∘ₗ (C.Hom a b).decomp.symm.toLinearMap

private theorem homExtend_apply {C : DGCat k} (hC : ZeroDegNonneg C) (a b : C.Obj)
    {W : Type} [AddCommGroup W] [Module k W]
    (Φ : Arrow C a b → W)
    (hadd : ∀ (f g : Arrow C a b) (hq : f.weight = g.weight), Φ (f.add g hq) = Φ f + Φ g)
    (hsmul : ∀ (r : k) (f : Arrow C a b), Φ (f.smul r) = r • Φ f)
    (f : Arrow C a b) :
    homExtend hC a b Φ hadd hsmul f.val = Φ f := by
  have hp : (0 : ℤ) = 0 ∧ (0 : ℤ) ≤ (f.weight : ℤ) := ⟨rfl, Int.natCast_nonneg f.weight⟩
  simp only [homExtend, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    (C.Hom a b).decomp_symm_of_mem (0, (f.weight : ℤ)) f.homogeneous,
    DirectSum.toModule_lof, dite_true, hp, and_self]
  exact congrArg Φ (Arrow.ext (Int.toNat_natCast f.weight) rfl)

/-- Two linear maps out of `(C.Hom a b).V` coincide if they agree on all homogeneous `Arrow`s. -/
private theorem hom_ext_arrow {C : DGCat k} (hC : ZeroDegNonneg C) {a b : C.Obj}
    {W : Type} [AddCommGroup W] [Module k W]
    {φ ψ : (C.Hom a b).V →ₗ[k] W}
    (h : ∀ f : Arrow C a b, φ f.val = ψ f.val) : φ = ψ := by
  refine (C.Hom a b).hom_ext fun hdeg q x hx => ?_
  by_cases hh : hdeg = 0
  · subst hh
    by_cases hq : 0 ≤ q
    · have hcast : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq
      exact h ⟨q.toNat, x, hcast.symm ▸ hx⟩
    · rw [hC.deg_q_nonneg a b q (lt_of_not_ge hq), Submodule.mem_bot] at hx
      rw [hx, map_zero, map_zero]
  · rw [hC.deg_h_zero a b hdeg q hh, Submodule.mem_bot] at hx
    rw [hx, map_zero, map_zero]

/-- Auxiliary recursion bundle for mapping `barT` into `Unreduced.Chains C`. -/
private structure TailToUnreducedData (C : DGCat k) (a : C.Obj) (n : ℕ) where
  eval : ∀ (c : C.Obj), Unreduced.Path C c a →
    (barT ((Bimodule.diagonal C).left a) n c).V →ₗ[k] Unreduced.Chains C
  slot_add : ∀ {c d e : C.Obj} (p : Unreduced.Path C c d)
    (f f' : Arrow C d e) (hq : f.weight = f'.weight) (s : Unreduced.Path C e a),
    eval c (p.append (.cons (f.add f' hq) s)) =
      eval c (p.append (.cons f s)) + eval c (p.append (.cons f' s))
  slot_smul : ∀ {c d e : C.Obj} (r : k) (p : Unreduced.Path C c d)
    (f : Arrow C d e) (s : Unreduced.Path C e a),
    eval c (p.append (.cons (f.smul r) s)) =
      r • eval c (p.append (.cons f s))

open Classical in
private def tailToUnreducedData {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) :
    (n : ℕ) → TailToUnreducedData C a n
  | 0 =>
    { eval := fun c p =>
        homExtend hC a c
          (fun g => Unreduced.tensor C (Unreduced.cyclic C g p))
          (fun f g hq => Unreduced.tensor_coeff_add C f g hq p)
          (fun r f => Unreduced.tensor_coeff_smul C r f p)
      slot_add := fun p f f' hq s => hom_ext_arrow hC fun g => by
        simp only [LinearMap.add_apply, homExtend_apply]
        exact Unreduced.tensor_bar_add C g p f f' hq s
      slot_smul := fun r p f s => hom_ext_arrow hC fun g => by
        simp only [LinearMap.smul_apply, homExtend_apply]
        exact Unreduced.tensor_bar_smul C r g p f s }
  | n + 1 =>
    let ih := tailToUnreducedData hC a n
    let ev : ∀ (c : C.Obj), Unreduced.Path C c a →
        (barT ((Bimodule.diagonal C).left a) (n + 1) c).V →ₗ[k] Unreduced.Chains C :=
      fun c p =>
        DirectSum.toModule k C.Obj (Unreduced.Chains C) fun b =>
          TensorProduct.lift <|
            homExtend hC b c
              (fun f => ih.eval b (.cons f p))
              (fun f f' hq => show ih.eval b (.cons (f.add f' hq) p) =
                ih.eval b (.cons f p) + ih.eval b (.cons f' p) from
                ih.slot_add (.nil b) f f' hq p)
              (fun r f => show ih.eval b (.cons (f.smul r) p) =
                r • ih.eval b (.cons f p) from
                ih.slot_smul r (.nil b) f p)
    have hev_gen : ∀ (c b : C.Obj) (p : Unreduced.Path C c a) (f : Arrow C b c)
        (t : (barT ((Bimodule.diagonal C).left a) n b).V),
        ev c p (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t) =
          ih.eval b (.cons f p) t := fun c b p f t =>
      (DirectSum.toModule_lof k
        (M := fun d => (C.Hom d c).V ⊗[k] (barT ((Bimodule.diagonal C).left a) n d).V)
        b (f.val ⊗ₜ[k] t)).trans <|
        (TensorProduct.lift.tmul f.val t).trans <|
          LinearMap.congr_fun (homExtend_apply hC b c _ _ _ f) t
    { eval := ev
      slot_add := fun p f f' hq s =>
        barStep_ext fun b u t => by
          let lhs : (C.Hom b _).V →ₗ[k] Unreduced.Chains C :=
            ev _ (p.append (.cons (f.add f' hq) s)) ∘ₗ
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b).flip t
          let rhs : (C.Hom b _).V →ₗ[k] Unreduced.Chains C :=
            (ev _ (p.append (.cons f s)) + ev _ (p.append (.cons f' s))) ∘ₗ
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b).flip t
          suffices h : lhs = rhs from LinearMap.congr_fun h u
          refine hom_ext_arrow hC fun g => ?_
          change ev _ (p.append (.cons (f.add f' hq) s))
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val t) =
            ev _ (p.append (.cons f s))
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val t) +
            ev _ (p.append (.cons f' s))
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val t)
          rw [hev_gen, hev_gen, hev_gen]
          exact LinearMap.congr_fun (ih.slot_add (.cons g p) f f' hq s) t
      slot_smul := fun r p f s =>
        barStep_ext fun b u t => by
          let lhs : (C.Hom b _).V →ₗ[k] Unreduced.Chains C :=
            ev _ (p.append (.cons (f.smul r) s)) ∘ₗ
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b).flip t
          let rhs : (C.Hom b _).V →ₗ[k] Unreduced.Chains C :=
            (r • ev _ (p.append (.cons f s))) ∘ₗ
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b).flip t
          suffices h : lhs = rhs from LinearMap.congr_fun h u
          refine hom_ext_arrow hC fun g => ?_
          change ev _ (p.append (.cons (f.smul r) s))
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val t) =
            r • ev _ (p.append (.cons f s))
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val t)
          rw [hev_gen, hev_gen]
          exact LinearMap.congr_fun (ih.slot_smul r (.cons g p) f s) t }

private def tailToUnreduced {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) (n : ℕ) (c : C.Obj)
    (p : Unreduced.Path C c a) :
    (barT ((Bimodule.diagonal C).left a) n c).V →ₗ[k] Unreduced.Chains C :=
  (tailToUnreducedData hC a n).eval c p

private theorem tailToUnreduced_zero {C : DGCat k} (hC : ZeroDegNonneg C) (a c : C.Obj)
    (p : Unreduced.Path C c a) (g : Arrow C a c) :
    tailToUnreduced hC a 0 c p g.val = Unreduced.tensor C (Unreduced.cyclic C g p) :=
  homExtend_apply hC a c
    (fun g => Unreduced.tensor C (Unreduced.cyclic C g p))
    (fun f g hq => Unreduced.tensor_coeff_add C f g hq p)
    (fun r f => Unreduced.tensor_coeff_smul C r f p) g

private theorem tailToUnreduced_succ {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) (n : ℕ)
    (c b : C.Obj) (p : Unreduced.Path C c a) (f : Arrow C b c)
    (t : (barT ((Bimodule.diagonal C).left a) n b).V) :
    tailToUnreduced hC a (n + 1) c p
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t) =
      tailToUnreduced hC a n b (.cons f p) t := by
  classical
  exact (DirectSum.toModule_lof k
    (M := fun d => (C.Hom d c).V ⊗[k] (barT ((Bimodule.diagonal C).left a) n d).V)
    b (f.val ⊗ₜ[k] t)).trans <|
    (TensorProduct.lift.tmul f.val t).trans <|
      LinearMap.congr_fun (homExtend_apply hC b c _ _ _ f) t

/-- Auxiliary recursion bundle evaluating `Unreduced.tailEval` on a bar tail with fixed suffix. -/
private structure TailRemData (C : DGCat k) (a : C.Obj) (n : ℕ) where
  eval : ∀ {d : C.Obj} (c : C.Obj), Unreduced.Path C c d → Unreduced.Path C d a →
    (barT ((Bimodule.diagonal C).left a) n c).V →ₗ[k] Unreduced.Chains C
  prefix_add : ∀ {c i j d : C.Obj} (p : Unreduced.Path C c i)
    (f f' : Arrow C i j) (hq : f.weight = f'.weight)
    (s : Unreduced.Path C j d) (t : Unreduced.Path C d a),
    eval c (p.append (.cons (f.add f' hq) s)) t =
      eval c (p.append (.cons f s)) t + eval c (p.append (.cons f' s)) t
  prefix_smul : ∀ {c i j d : C.Obj} (r : k) (p : Unreduced.Path C c i)
    (f : Arrow C i j) (s : Unreduced.Path C j d) (t : Unreduced.Path C d a),
    eval c (p.append (.cons (f.smul r) s)) t =
      r • eval c (p.append (.cons f s)) t

open Classical in
private def tailRemData {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) :
    (n : ℕ) → TailRemData C a n
  | 0 =>
    { eval := fun c q p =>
        homExtend hC a c
          (fun g => Unreduced.tailEval g q p)
          (fun g g' hq => Unreduced.tailEval_coeff_add g g' hq q p)
          (fun r g => Unreduced.tailEval_coeff_smul r g q p)
      prefix_add := fun p f f' hq s t => hom_ext_arrow hC fun g => by
        simp only [LinearMap.add_apply, homExtend_apply]
        exact Unreduced.tailEval_prefix_add g p f f' hq s t
      prefix_smul := fun r p f s t => hom_ext_arrow hC fun g => by
        simp only [LinearMap.smul_apply, homExtend_apply]
        exact Unreduced.tailEval_prefix_smul r g p f s t }
  | n + 1 =>
    let ih := tailRemData hC a n
    let ev : ∀ {d : C.Obj} (c : C.Obj), Unreduced.Path C c d → Unreduced.Path C d a →
        (barT ((Bimodule.diagonal C).left a) (n + 1) c).V →ₗ[k] Unreduced.Chains C :=
      fun c q p =>
        DirectSum.toModule k C.Obj (Unreduced.Chains C) fun b =>
          TensorProduct.lift <|
            homExtend hC b c
              (fun f => ih.eval b (.cons f q) p)
              (fun f f' hq => show ih.eval b (.cons (f.add f' hq) q) p =
                ih.eval b (.cons f q) p + ih.eval b (.cons f' q) p from
                ih.prefix_add (.nil b) f f' hq q p)
              (fun r f => show ih.eval b (.cons (f.smul r) q) p =
                r • ih.eval b (.cons f q) p from
                ih.prefix_smul r (.nil b) f q p)
    have hev_gen : ∀ {d : C.Obj} (c b : C.Obj) (q : Unreduced.Path C c d)
        (p : Unreduced.Path C d a) (f : Arrow C b c)
        (t : (barT ((Bimodule.diagonal C).left a) n b).V),
        ev c q p (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t) =
          ih.eval b (.cons f q) p t := fun c b q p f t =>
      (DirectSum.toModule_lof k
        (M := fun e => (C.Hom e c).V ⊗[k] (barT ((Bimodule.diagonal C).left a) n e).V)
        b (f.val ⊗ₜ[k] t)).trans <|
        (TensorProduct.lift.tmul f.val t).trans <|
          LinearMap.congr_fun (homExtend_apply hC b c _ _ _ f) t
    { eval := ev
      prefix_add := fun p f f' hq s t =>
        barStep_ext fun b u x => by
          let lhs : (C.Hom b _).V →ₗ[k] Unreduced.Chains C :=
            ev _ (p.append (.cons (f.add f' hq) s)) t ∘ₗ
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b).flip x
          let rhs : (C.Hom b _).V →ₗ[k] Unreduced.Chains C :=
            (ev _ (p.append (.cons f s)) t + ev _ (p.append (.cons f' s)) t) ∘ₗ
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b).flip x
          suffices h : lhs = rhs from LinearMap.congr_fun h u
          refine hom_ext_arrow hC fun g => ?_
          change ev _ (p.append (.cons (f.add f' hq) s)) t
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val x) =
            ev _ (p.append (.cons f s)) t
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val x) +
            ev _ (p.append (.cons f' s)) t
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val x)
          rw [hev_gen, hev_gen, hev_gen]
          exact LinearMap.congr_fun (ih.prefix_add (.cons g p) f f' hq s t) x
      prefix_smul := fun r p f s t =>
        barStep_ext fun b u x => by
          let lhs : (C.Hom b _).V →ₗ[k] Unreduced.Chains C :=
            ev _ (p.append (.cons (f.smul r) s)) t ∘ₗ
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b).flip x
          let rhs : (C.Hom b _).V →ₗ[k] Unreduced.Chains C :=
            (r • ev _ (p.append (.cons f s)) t) ∘ₗ
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b).flip x
          suffices h : lhs = rhs from LinearMap.congr_fun h u
          refine hom_ext_arrow hC fun g => ?_
          change ev _ (p.append (.cons (f.smul r) s)) t
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val x) =
            r • ev _ (p.append (.cons f s)) t
              (barGen C (barT ((Bimodule.diagonal C).left a) n) _ b g.val x)
          rw [hev_gen, hev_gen]
          exact LinearMap.congr_fun (ih.prefix_smul r (.cons g p) f s t) x }

private def tailRem {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) (n : ℕ) {d : C.Obj}
    (c : C.Obj) (q : Unreduced.Path C c d) (p : Unreduced.Path C d a) :
    (barT ((Bimodule.diagonal C).left a) n c).V →ₗ[k] Unreduced.Chains C :=
  (tailRemData hC a n).eval c q p

private theorem tailRem_zero {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) {d : C.Obj}
    (c : C.Obj) (q : Unreduced.Path C c d) (p : Unreduced.Path C d a) (g : Arrow C a c) :
    tailRem hC a 0 c q p g.val = Unreduced.tailEval g q p :=
  homExtend_apply hC a c
    (fun g => Unreduced.tailEval g q p)
    (fun g g' hq => Unreduced.tailEval_coeff_add g g' hq q p)
    (fun r g => Unreduced.tailEval_coeff_smul r g q p) g

private theorem tailRem_succ {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) (n : ℕ)
    {d : C.Obj} (c b : C.Obj) (q : Unreduced.Path C c d) (p : Unreduced.Path C d a)
    (f : Arrow C b c) (t : (barT ((Bimodule.diagonal C).left a) n b).V) :
    tailRem hC a (n + 1) c q p
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t) =
      tailRem hC a n b (.cons f q) p t := by
  classical
  exact (DirectSum.toModule_lof k
    (M := fun e => (C.Hom e c).V ⊗[k] (barT ((Bimodule.diagonal C).left a) n e).V)
    b (f.val ⊗ₜ[k] t)).trans <|
    (TensorProduct.lift.tmul f.val t).trans <|
      LinearMap.congr_fun (homExtend_apply hC b c _ _ _ f) t

private theorem tailRem_cons_cons {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) :
    ∀ (n : ℕ) {b₁ b₂ c c' : C.Obj} (q : Unreduced.Path C c b₂) (f₂ : Arrow C b₂ b₁)
      (f₁ : Arrow C b₁ c') (p : Unreduced.Path C c' a)
      (t : (barT ((Bimodule.diagonal C).left a) n c).V),
      tailRem hC a n c q (.cons f₂ (.cons f₁ p)) t =
        tailToUnreduced hC a n c (q.append (.cons (f₂.comp f₁) p)) t -
          tailRem hC a n c (q.append (.cons f₂ (.nil b₁))) (.cons f₁ p) t
  | 0, _, _, _, _, q, f₂, f₁, p, t => by
    suffices h : tailRem hC a 0 _ q (.cons f₂ (.cons f₁ p)) =
        tailToUnreduced hC a 0 _ (q.append (.cons (f₂.comp f₁) p)) -
          tailRem hC a 0 _ (q.append (.cons f₂ (.nil _))) (.cons f₁ p) from
      LinearMap.congr_fun h t
    refine hom_ext_arrow hC fun g => ?_
    change tailRem hC a 0 _ q (.cons f₂ (.cons f₁ p)) g.val =
      tailToUnreduced hC a 0 _ (q.append (.cons (f₂.comp f₁) p)) g.val -
        tailRem hC a 0 _ (q.append (.cons f₂ (.nil _))) (.cons f₁ p) g.val
    rw [tailRem_zero, tailToUnreduced_zero, tailRem_zero, Unreduced.tailEval_cons,
      Unreduced.headTensor, Unreduced.OpenWord.contract, Unreduced.evalPrefix_single]
  | n + 1, _, _, c, _, q, f₂, f₁, p, t => by
    suffices h : tailRem hC a (n + 1) c q (.cons f₂ (.cons f₁ p)) =
        tailToUnreduced hC a (n + 1) c (q.append (.cons (f₂.comp f₁) p)) -
          tailRem hC a (n + 1) c (q.append (.cons f₂ (.nil _))) (.cons f₁ p) from
      LinearMap.congr_fun h t
    refine barStep_ext fun b u t' => ?_
    let L : (C.Hom b c).V →ₗ[k] Unreduced.Chains C :=
      tailRem hC a (n + 1) c q (.cons f₂ (.cons f₁ p)) ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b).flip t'
    let R : (C.Hom b c).V →ₗ[k] Unreduced.Chains C :=
      (tailToUnreduced hC a (n + 1) c (q.append (.cons (f₂.comp f₁) p)) -
        tailRem hC a (n + 1) c (q.append (.cons f₂ (.nil _))) (.cons f₁ p)) ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b).flip t'
    suffices h' : L = R from LinearMap.congr_fun h' u
    refine hom_ext_arrow hC fun g => ?_
    change tailRem hC a (n + 1) c q (.cons f₂ (.cons f₁ p))
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b g.val t') =
      tailToUnreduced hC a (n + 1) c (q.append (.cons (f₂.comp f₁) p))
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b g.val t') -
      tailRem hC a (n + 1) c (q.append (.cons f₂ (.nil _))) (.cons f₁ p)
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b g.val t')
    rw [tailRem_succ, tailToUnreduced_succ, tailRem_succ]
    exact tailRem_cons_cons hC a n (.cons g q) f₂ f₁ p t'

private theorem tailRem_single_eq_rightTail {C : DGCat k} (hC : ZeroDegNonneg C) (a b₁ : C.Obj)
    (f₁ : Arrow C b₁ a) :
    ∀ (n : ℕ) (c : C.Obj) (q : Unreduced.Path C c b₁)
      (t : (barT ((Bimodule.diagonal C).left a) n c).V),
      tailRem hC a n c q (.cons f₁ (.nil a)) t =
        tailToUnreduced hC b₁ n c q (Trace.rawRightTail (Bimodule.diagonal C) b₁ a n c t f₁.val)
  | 0, c, q, t => by
    suffices h : tailRem hC a 0 c q (.cons f₁ (.nil a)) =
        tailToUnreduced hC b₁ 0 c q ∘ₗ
          (Trace.rawRightTail (Bimodule.diagonal C) b₁ a 0 c).flip f₁.val from
      LinearMap.congr_fun h t
    refine hom_ext_arrow hC fun g => ?_
    change tailRem hC a 0 c q (.cons f₁ (.nil a)) g.val =
      tailToUnreduced hC b₁ 0 c q (f₁.comp g).val
    rw [tailRem_zero, tailToUnreduced_zero, Unreduced.tailEval_cons, Unreduced.tailEval_nil,
      sub_zero, Unreduced.headTensor, Unreduced.OpenWord.contract, Unreduced.evalPrefix_single,
      Unreduced.Path.append_nil]
  | n + 1, c, q, t => by
    suffices h : tailRem hC a (n + 1) c q (.cons f₁ (.nil a)) =
        tailToUnreduced hC b₁ (n + 1) c q ∘ₗ
          (Trace.rawRightTail (Bimodule.diagonal C) b₁ a (n + 1) c).flip f₁.val from
      LinearMap.congr_fun h t
    refine barStep_ext fun d u t' => ?_
    let L : (C.Hom d c).V →ₗ[k] Unreduced.Chains C :=
      tailRem hC a (n + 1) c q (.cons f₁ (.nil a)) ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c d).flip t'
    let R : (C.Hom d c).V →ₗ[k] Unreduced.Chains C :=
      tailToUnreduced hC b₁ (n + 1) c q ∘ₗ
        (Trace.rawRightTail (Bimodule.diagonal C) b₁ a (n + 1) c).flip f₁.val ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c d).flip t'
    suffices h' : L = R from LinearMap.congr_fun h' u
    refine hom_ext_arrow hC fun g => ?_
    change tailRem hC a (n + 1) c q (.cons f₁ (.nil a))
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c d g.val t') =
      tailToUnreduced hC b₁ (n + 1) c q
        (Trace.rawRightTail (Bimodule.diagonal C) b₁ a (n + 1) c
          (barGen C (barT ((Bimodule.diagonal C).left a) n) c d g.val t') f₁.val)
    rw [Trace.rawRightTail_gen, tailRem_succ, tailToUnreduced_succ]
    exact tailRem_single_eq_rightTail hC a b₁ f₁ n d (.cons g q) t'

private theorem boundary_tailToUnreduced_gen {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) :
    ∀ (n : ℕ) (c b : C.Obj) (p : Unreduced.Path C c a) (f : Arrow C b c)
      (t : (barT ((Bimodule.diagonal C).left a) n b).V),
      Unreduced.boundary C (tailToUnreduced hC a (n + 1) c p
          (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t)) =
        (Int.negOnePow (n : ℤ) : ℤ) •
          tailToUnreduced hC a n c p
            (barFace ((Bimodule.diagonal C).left a) n c
              (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t)) -
        (Int.negOnePow (n : ℤ) : ℤ) •
          tailRem hC a n b (.nil b) (.cons f p) t
  | 0, c, b, p, f, t => by
    suffices h : Unreduced.boundary C ∘ₗ tailToUnreduced hC a 1 c p ∘ₗ
          barGen C (barT ((Bimodule.diagonal C).left a) 0) c b f.val =
        tailToUnreduced hC a 0 c p ∘ₗ barFace ((Bimodule.diagonal C).left a) 0 c ∘ₗ
            barGen C (barT ((Bimodule.diagonal C).left a) 0) c b f.val -
          tailRem hC a 0 b (.nil b) (.cons f p) by
      rw [Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul, one_smul]
      exact LinearMap.congr_fun h t
    refine hom_ext_arrow hC fun g => ?_
    change Unreduced.boundary C
        (tailToUnreduced hC a 1 c p
          (barGen C (barT ((Bimodule.diagonal C).left a) 0) c b f.val g.val)) =
      tailToUnreduced hC a 0 c p
          (barFace ((Bimodule.diagonal C).left a) 0 c
            (barGen C (barT ((Bimodule.diagonal C).left a) 0) c b f.val g.val)) -
        tailRem hC a 0 b (.nil b) (.cons f p) g.val
    rw [tailToUnreduced_succ, tailToUnreduced_zero, tailRem_zero, Unreduced.boundary_tensor,
      Unreduced.boundaryEval_eq]
    have hbf : barFace ((Bimodule.diagonal C).left a) 0 c
        (barGen C (barT ((Bimodule.diagonal C).left a) 0) c b f.val g.val) = (g.comp f).val :=
      barFaceZero_gen ((Bimodule.diagonal C).left a) c b f.val g.val
    rw [hbf, tailToUnreduced_zero]
    rfl
  | n + 1, c, b, p, f, t => by
    suffices h : Unreduced.boundary C ∘ₗ tailToUnreduced hC a (n + 2) c p ∘ₗ
          barGen C (barT ((Bimodule.diagonal C).left a) (n + 1)) c b f.val =
        (Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ) •
          (tailToUnreduced hC a (n + 1) c p ∘ₗ
            barFace ((Bimodule.diagonal C).left a) (n + 1) c ∘ₗ
            barGen C (barT ((Bimodule.diagonal C).left a) (n + 1)) c b f.val) -
        (Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ) •
          tailRem hC a (n + 1) b (.nil b) (.cons f p) from LinearMap.congr_fun h t
    refine barStep_ext fun b₂ u t' => ?_
    let L : (C.Hom b₂ b).V →ₗ[k] Unreduced.Chains C :=
      (Unreduced.boundary C ∘ₗ tailToUnreduced hC a (n + 2) c p ∘ₗ
        barGen C (barT ((Bimodule.diagonal C).left a) (n + 1)) c b f.val) ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) b b₂).flip t'
    let R : (C.Hom b₂ b).V →ₗ[k] Unreduced.Chains C :=
      ((Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ) •
          (tailToUnreduced hC a (n + 1) c p ∘ₗ
            barFace ((Bimodule.diagonal C).left a) (n + 1) c ∘ₗ
            barGen C (barT ((Bimodule.diagonal C).left a) (n + 1)) c b f.val) -
        (Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ) •
          tailRem hC a (n + 1) b (.nil b) (.cons f p)) ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) b b₂).flip t'
    suffices h' : L = R from LinearMap.congr_fun h' u
    refine hom_ext_arrow hC fun g => ?_
    change Unreduced.boundary C (tailToUnreduced hC a (n + 2) c p
        (barGen C (barT ((Bimodule.diagonal C).left a) (n + 1)) c b f.val
          (barGen C (barT ((Bimodule.diagonal C).left a) n) b b₂ g.val t'))) =
      (Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ) •
        tailToUnreduced hC a (n + 1) c p
          (barFace ((Bimodule.diagonal C).left a) (n + 1) c
            (barGen C (barT ((Bimodule.diagonal C).left a) (n + 1)) c b f.val
              (barGen C (barT ((Bimodule.diagonal C).left a) n) b b₂ g.val t'))) -
      (Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ) •
        tailRem hC a (n + 1) b (.nil b) (.cons f p)
          (barGen C (barT ((Bimodule.diagonal C).left a) n) b b₂ g.val t')
    rw [tailToUnreduced_succ, boundary_tailToUnreduced_gen hC a n b b₂ (.cons f p) g t']
    have hbf : barFace ((Bimodule.diagonal C).left a) (n + 1) c
        (barGen C (barT ((Bimodule.diagonal C).left a) (n + 1)) c b f.val
          (barGen C (barT ((Bimodule.diagonal C).left a) n) b b₂ g.val t')) =
        barGen C (barT ((Bimodule.diagonal C).left a) n) c b₂ (g.comp f).val t' -
          barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val
            (barFace ((Bimodule.diagonal C).left a) n b
              (barGen C (barT ((Bimodule.diagonal C).left a) n) b b₂ g.val t')) := by
      refine (barFaceStep_gen (barT ((Bimodule.diagonal C).left a) n)
        (barFace ((Bimodule.diagonal C).left a) n) c b f.val _).trans ?_
      rw [barMulL_gen, hC.sgn_eq_id]
      rfl
    have hsgn : (Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ) = -(Int.negOnePow (n : ℤ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg]
    rw [hbf, map_sub, tailToUnreduced_succ, tailToUnreduced_succ, tailRem_succ,
      tailRem_cons_cons hC a n (.nil b₂) g f p t', hsgn]
    simp only [Unreduced.Path.append, neg_smul, smul_sub]
    abel

private theorem rawInternalComplex_d_eq_zero {C : DGCat k} (hC : ZeroDegNonneg C) :
    (Trace.rawInternalComplex (Bimodule.diagonal C)).d = 0 := by
  have hbar : ∀ (a : C.Obj) (n : ℕ) (c : C.Obj),
      (barT ((Bimodule.diagonal C).left a) n c).d = 0 := by
    intro a n
    induction n with
    | zero => intro c; exact hC.d_eq_zero a c
    | succ n ih =>
      intro c
      refine barStep_ext fun b f t => ?_
      change (barStep C (barT ((Bimodule.diagonal C).left a) n) c).d
          (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f t) = 0
      rw [barStep_d_gen, hC.d_eq_zero b c, ih b]
      simp only [LinearMap.zero_apply, map_zero, neg_zero, sub_self]
  refine GComplex.sum_ext fun n x => ?_
  rw [GComplex.sum_d_incl, LinearMap.zero_apply]
  suffices hx : (Trace.rawLayerComplex (Bimodule.diagonal C) n).d x = 0 by
    rw [hx, map_zero]
  suffices hl : (Trace.rawLayerComplex (Bimodule.diagonal C) n).d = 0 from LinearMap.congr_fun hl x
  refine GComplex.sum_ext fun a y => ?_
  rw [GComplex.sum_d_incl, hbar a n a, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

private theorem tailToUnreduced_mem {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (p : Unreduced.Path C c a) {h q : ℤ}
      {t : (barT ((Bimodule.diagonal C).left a) n c).V},
      t ∈ (barT ((Bimodule.diagonal C).left a) n c).deg h q →
        tailToUnreduced hC a n c p t ∈
          Unreduced.degree C (h - (p.length : ℤ)) (q + (p.weight : ℤ))
  | 0, c, p, h, q, t, ht => by
    by_cases hh : h = 0
    · subst hh
      by_cases hq : 0 ≤ q
      · have hcast : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq
        let g : Arrow C a c := ⟨q.toNat, t, hcast.symm ▸ ht⟩
        have hg : tailToUnreduced hC a 0 c p g.val = Unreduced.tensor C (Unreduced.cyclic C g p) :=
          tailToUnreduced_zero hC a c p g
        change tailToUnreduced hC a 0 c p g.val ∈ _
        rw [hg]
        have hm := Unreduced.tensor_mem_degree (Unreduced.cyclic C g p)
        simpa only [Unreduced.cyclic, Unreduced.Word.degree, zero_sub, Nat.cast_add, g, hcast]
          using hm
      · change t ∈ (C.Hom a c).deg 0 q at ht
        rw [hC.deg_q_nonneg a c q (lt_of_not_ge hq), Submodule.mem_bot] at ht
        rw [ht, map_zero]
        exact zero_mem _
    · change t ∈ (C.Hom a c).deg h q at ht
      rw [hC.deg_h_zero a c h q hh, Submodule.mem_bot] at ht
      rw [ht, map_zero]
      exact zero_mem _
  | n + 1, c, p, h, q, t, ht => by
    refine (barStep_deg_le
      (S := (Unreduced.degree C (h - (p.length : ℤ)) (q + (p.weight : ℤ))).comap
        (tailToUnreduced hC a (n + 1) c p))
      fun b h₁ q₁ f y hf hy => ?_) ht
    rw [Submodule.mem_comap]
    by_cases hh₁ : h₁ + 1 = 0
    · by_cases hq₁ : 0 ≤ q₁
      · have hcast : ((q₁.toNat : ℕ) : ℤ) = q₁ := Int.toNat_of_nonneg hq₁
        let f' : Arrow C b c := ⟨q₁.toNat, f, by rwa [← hh₁, hcast]⟩
        change tailToUnreduced hC a (n + 1) c p
            (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f'.val y) ∈ _
        rw [tailToUnreduced_succ]
        have hm := tailToUnreduced_mem hC a n b (.cons f' p) hy
        have hlen : ((Unreduced.Path.cons f' p).length : ℤ) = (p.length : ℤ) + 1 := by
          simp [Unreduced.Path.length]
        have hwt : ((Unreduced.Path.cons f' p).weight : ℤ) = q₁ + (p.weight : ℤ) := by
          simp [Unreduced.Path.weight, f', hcast]
        have h1 : h - h₁ - ((Unreduced.Path.cons f' p).length : ℤ) = h - (p.length : ℤ) := by
          rw [hlen]; omega
        have h2 : q - q₁ + ((Unreduced.Path.cons f' p).weight : ℤ) = q + (p.weight : ℤ) := by
          rw [hwt]; omega
        rwa [h1, h2] at hm
      · rw [show h₁ + 1 = 0 from hh₁] at hf
        rw [hC.deg_q_nonneg b c q₁ (lt_of_not_ge hq₁), Submodule.mem_bot] at hf
        rw [hf, map_zero, LinearMap.zero_apply, map_zero]
        exact zero_mem _
    · rw [hC.deg_h_zero b c (h₁ + 1) q₁ hh₁, Submodule.mem_bot] at hf
      rw [hf, map_zero, LinearMap.zero_apply, map_zero]
      exact zero_mem _

open Classical in
/-- Underlying linear map from `Trace.rawComplex (Bimodule.diagonal C)` to
`Hochschild.Unreduced.complex C`. -/
private def rawToUnreducedMap {C : DGCat k} (hC : ZeroDegNonneg C) :
    Trace.RawChains (Bimodule.diagonal C) →ₗ[k] Unreduced.Chains C :=
  DirectSum.toModule k ℕ (Unreduced.Chains C) fun n =>
    revSign n • DirectSum.toModule k C.Obj (Unreduced.Chains C) fun a =>
      tailToUnreduced hC a n a (.nil a)

private theorem rawToUnreducedMap_incl {C : DGCat k} (hC : ZeroDegNonneg C)
    (n : ℕ) (a : C.Obj) (t : (barT ((Bimodule.diagonal C).left a) n a).V) :
    rawToUnreducedMap hC
        (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n
          (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) n d) a t)) =
      revSign n • tailToUnreduced hC a n a (.nil a) t := by
  classical
  have h1 : GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n
      (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) n d) a t) =
      DirectSum.lof k ℕ (fun m => Trace.RawLayer (Bimodule.diagonal C) m) n
        (DirectSum.lof k C.Obj (fun d => (barT ((Bimodule.diagonal C).left d) n d).V) a t) :=
    lof_dec_irrel _ instDecidableEqNat n _
  rw [h1]
  refine (DirectSum.toModule_lof k
    (M := fun m => Trace.RawLayer (Bimodule.diagonal C) m) n _).trans ?_
  change revSign n • (DirectSum.toModule k C.Obj (Unreduced.Chains C)
      (fun d => tailToUnreduced hC d n d (.nil d))
      (DirectSum.lof k C.Obj (fun d => (barT ((Bimodule.diagonal C).left d) n d).V) a t)) = _
  rw [DirectSum.toModule_lof]

/-- Bigraded chain map `Trace.rawComplex (Bimodule.diagonal C) → Hochschild.Unreduced.complex C`. -/
private def rawToUnreduced {C : DGCat k} (hC : ZeroDegNonneg C) :
    GComplex.Hom (Trace.rawComplex (Bimodule.diagonal C)) (Unreduced.complex C) where
  f := rawToUnreducedMap hC
  comm := by
    refine GComplex.sum_ext (A := Trace.rawLayerComplex (Bimodule.diagonal C)) fun n x => ?_
    change rawToUnreducedMap hC
        ((Trace.rawInternalComplex (Bimodule.diagonal C)).d
            (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n x) +
          Trace.rawBoundary (Bimodule.diagonal C)
            (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n x)) =
      Unreduced.boundary C (rawToUnreducedMap hC
        (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n x))
    rw [rawInternalComplex_d_eq_zero hC, LinearMap.zero_apply, zero_add]
    rcases n with _ | n
    · rw [Trace.rawBoundary_incl_zero, map_zero]
      suffices h0 : Unreduced.boundary C ∘ₗ rawToUnreducedMap hC ∘ₗ
          GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) 0 = 0 from
        (LinearMap.congr_fun h0 x).symm
      refine GComplex.sum_ext (A := fun a => barT ((Bimodule.diagonal C).left a) 0 a) fun a y => ?_
      change Unreduced.boundary C (rawToUnreducedMap hC
          (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) 0
            (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) 0 d) a y))) = 0
      rw [rawToUnreducedMap_incl, revSign, one_smul]
      suffices hy : Unreduced.boundary C ∘ₗ tailToUnreduced hC a 0 a (.nil a) = 0 from
        LinearMap.congr_fun hy y
      refine hom_ext_arrow hC fun g => ?_
      change Unreduced.boundary C (tailToUnreduced hC a 0 a (.nil a) g.val) = 0
      rw [tailToUnreduced_zero, Unreduced.boundary_tensor, Unreduced.boundaryEval_eq,
        Unreduced.tailEval_nil, sub_zero]
      rfl
    · rw [Trace.rawBoundary_incl_succ]
      suffices hs : rawToUnreducedMap hC ∘ₗ
            GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n ∘ₗ
            Trace.rawBoundaryLayer (Bimodule.diagonal C) n =
          Unreduced.boundary C ∘ₗ rawToUnreducedMap hC ∘ₗ
            GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) (n + 1) from
        LinearMap.congr_fun hs x
      refine Trace.rawPositive_ext (Bimodule.diagonal C) n fun a b u t => ?_
      let L : (C.Hom b a).V →ₗ[k] Unreduced.Chains C :=
        (rawToUnreducedMap hC ∘ₗ
          GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n ∘ₗ
          Trace.rawBoundaryLayer (Bimodule.diagonal C) n) ∘ₗ
          (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) (n + 1) d) a ∘ₗ
            (barGen C (barT ((Bimodule.diagonal C).left a) n) a b).flip t)
      let R : (C.Hom b a).V →ₗ[k] Unreduced.Chains C :=
        (Unreduced.boundary C ∘ₗ rawToUnreducedMap hC ∘ₗ
          GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) (n + 1)) ∘ₗ
          (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) (n + 1) d) a ∘ₗ
            (barGen C (barT ((Bimodule.diagonal C).left a) n) a b).flip t)
      suffices h' : L = R from LinearMap.congr_fun h' u
      refine hom_ext_arrow hC fun f => ?_
      have hrot : Trace.rawRotate (Bimodule.diagonal C) n a b (f.val ⊗ₜ[k] t) =
          Trace.rawRightTail (Bimodule.diagonal C) b a n b t f.val := by
        let φ : (barT ((Bimodule.diagonal C).left a) n b).V →ₗ[k]
            (barT ((Bimodule.diagonal C).left b) n b).V :=
          Trace.rawRotate (Bimodule.diagonal C) n a b ∘ₗ
            TensorProduct.mk k (C.Hom b a).V _ f.val
        let ψ : (barT ((Bimodule.diagonal C).left a) n b).V →ₗ[k]
            (barT ((Bimodule.diagonal C).left b) n b).V :=
          (Trace.rawRightTail (Bimodule.diagonal C) b a n b).flip f.val
        suffices heq : φ = ψ from LinearMap.congr_fun heq t
        refine (barT ((Bimodule.diagonal C).left a) n b).hom_ext fun ht qt z hz => ?_
        change Trace.rawRotate (Bimodule.diagonal C) n a b (f.val ⊗ₜ[k] z) =
          Trace.rawRightTail (Bimodule.diagonal C) b a n b z f.val
        rw [Trace.rawRotate_tmul (Bimodule.diagonal C) n a b f.homogeneous hz,
          zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      change rawToUnreducedMap hC
          (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n
            (Trace.rawNoncyclic (Bimodule.diagonal C) n
                (Trace.rawGen (Bimodule.diagonal C) n a b f.val t) +
              Trace.rawCyclic (Bimodule.diagonal C) n
                (Trace.rawGen (Bimodule.diagonal C) n a b f.val t))) =
        Unreduced.boundary C (rawToUnreducedMap hC
          (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) (n + 1)
            (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) (n + 1) d) a
              (barGen C (barT ((Bimodule.diagonal C).left a) n) a b f.val t))))
      rw [Trace.rawNoncyclic_gen, Trace.rawCyclic_gen, hrot, map_add, map_add, map_neg, map_neg,
        rawToUnreducedMap_incl, rawToUnreducedMap_incl, rawToUnreducedMap_incl,
        ← tailRem_single_eq_rightTail hC a b f n b (.nil b) t, map_zsmul,
        boundary_tailToUnreduced_gen hC a n a b (.nil a) f t, smul_sub, smul_smul, smul_smul,
        show revSign (n + 1) * (Int.negOnePow (n : ℤ) : ℤ) = revSign n by
          rw [mul_comm]; exact negOnePow_mul_revSign_succ n, sub_eq_add_neg]
  deg_le h q := by
    refine GComplex.sum_deg_le (A := Trace.rawLayerComplex (Bimodule.diagonal C))
      (S := (Unreduced.degree C h q).comap (rawToUnreducedMap hC)) fun n x hx => ?_
    refine (GComplex.sum_deg_le (A := fun a => barT ((Bimodule.diagonal C).left a) n a)
      (S := (Unreduced.degree C h q).comap
        (rawToUnreducedMap hC ∘ₗ
          GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n))
      fun a t ht => ?_) hx
    rw [Submodule.mem_comap]
    change rawToUnreducedMap hC
        (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n
          (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) n d) a t)) ∈ _
    rw [rawToUnreducedMap_incl]
    have hm := tailToUnreduced_mem hC a n a (.nil a) ht
    simp only [Unreduced.Path.length, Unreduced.Path.weight, Nat.cast_zero, sub_zero,
      add_zero] at hm
    exact zsmul_mem hm (revSign n)

/-- Fold an unreduced bar path left-to-right into a raw cyclic Hochschild chain. -/
private def foldPathToRaw {C : DGCat k} (a : C.Obj) :
    ∀ {b : C.Obj} (n : ℕ), Unreduced.Path C b a →
      (barT ((Bimodule.diagonal C).left a) n b).V →ₗ[k] Trace.RawChains (Bimodule.diagonal C)
  | _, n, .nil _ =>
      revSign n •
        (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n ∘ₗ
          GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) n d) a)
  | _, n, .cons f p =>
      foldPathToRaw a (n + 1) p ∘ₗ
        barGen C (barT ((Bimodule.diagonal C).left a) n) _ _ f.val

private theorem barGen_zero_left {C : DGCat k} (W : C.Obj → GComplex k) (c b : C.Obj)
    (t : (W b).V) : barGen C W c b 0 t = 0 := by
  rw [map_zero, LinearMap.zero_apply]

private theorem barGen_add_left {C : DGCat k} (W : C.Obj → GComplex k) (c b : C.Obj)
    (f₁ f₂ : (C.Hom b c).V) (t : (W b).V) :
    barGen C W c b (f₁ + f₂) t = barGen C W c b f₁ t + barGen C W c b f₂ t := by
  rw [map_add, LinearMap.add_apply]

private theorem barGen_smul_left {C : DGCat k} (W : C.Obj → GComplex k) (c b : C.Obj)
    (r : k) (f : (C.Hom b c).V) (t : (W b).V) :
    barGen C W c b (r • f) t = r • barGen C W c b f t := by
  rw [map_smul, LinearMap.smul_apply]

private theorem foldPathToRaw_slot_add {C : DGCat k} (a : C.Obj) :
    ∀ {b c d : C.Obj} (n : ℕ) (p : Unreduced.Path C b c) (f f' : Arrow C c d)
      (hq : f.weight = f'.weight) (s : Unreduced.Path C d a)
      (t : (barT ((Bimodule.diagonal C).left a) n b).V),
      foldPathToRaw a n (p.append (.cons (f.add f' hq) s)) t =
        foldPathToRaw a n (p.append (.cons f s)) t +
          foldPathToRaw a n (p.append (.cons f' s)) t
  | _, _, _, n, .nil _, f, f', _, s, t =>
    (congrArg (foldPathToRaw a (n + 1) s)
      (barGen_add_left (barT ((Bimodule.diagonal C).left a) n) _ _ f.val f'.val t)).trans
      (map_add (foldPathToRaw a (n + 1) s) _ _)
  | _, _, _, n, .cons _ p, f, f', hq, s, _ =>
    foldPathToRaw_slot_add a (n + 1) p f f' hq s _

private theorem foldPathToRaw_slot_smul {C : DGCat k} (a : C.Obj) :
    ∀ {b c d : C.Obj} (n : ℕ) (r : k) (p : Unreduced.Path C b c) (f : Arrow C c d)
      (s : Unreduced.Path C d a) (t : (barT ((Bimodule.diagonal C).left a) n b).V),
      foldPathToRaw a n (p.append (.cons (f.smul r) s)) t =
        r • foldPathToRaw a n (p.append (.cons f s)) t
  | _, _, _, n, r, .nil _, f, s, t =>
    (congrArg (foldPathToRaw a (n + 1) s)
      (barGen_smul_left (barT ((Bimodule.diagonal C).left a) n) _ _ r f.val t)).trans
      (map_smul (foldPathToRaw a (n + 1) s) r _)
  | _, _, _, n, r, .cons _ p, f, s, _ =>
    foldPathToRaw_slot_smul a (n + 1) r p f s _

private def unreducedToRawRaw (C : DGCat k) :
    Unreduced.Raw C →ₗ[k] Trace.RawChains (Bimodule.diagonal C) :=
  Finsupp.lsum k fun w =>
    LinearMap.toSpanSingleton k _ (foldPathToRaw w.endObj 0 w.path w.coeff.val)

private theorem unreducedToRawRaw_relation {C : DGCat k} {x : Unreduced.Raw C}
    (hx : Unreduced.Relation C x) : unreducedToRawRaw C x = 0 := by
  cases hx with
  | coeff_add f g hq p =>
    simp only [unreducedToRawRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, Unreduced.cyclic, Arrow.add, sub_self]
  | coeff_smul r f p =>
    simp only [unreducedToRawRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, Unreduced.cyclic, Arrow.smul, sub_self]
  | bar_add g p f f' hq s =>
    simp only [unreducedToRawRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, Unreduced.barSlot, Unreduced.cyclic,
      foldPathToRaw_slot_add, sub_self]
  | bar_smul r g p f s =>
    simp only [unreducedToRawRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, Unreduced.barSlot, Unreduced.cyclic,
      foldPathToRaw_slot_smul, sub_self]

private def unreducedToRawMap (C : DGCat k) :
    Unreduced.Chains C →ₗ[k] Trace.RawChains (Bimodule.diagonal C) :=
  Unreduced.lift C (unreducedToRawRaw C) fun _ hx => unreducedToRawRaw_relation hx

private theorem unreducedToRawMap_tensor (C : DGCat k) (w : Unreduced.Word C) :
    unreducedToRawMap C (Unreduced.tensor C w) =
      foldPathToRaw w.endObj 0 w.path w.coeff.val := by
  change unreducedToRawRaw C (Finsupp.single w 1) = _
  simp only [unreducedToRawRaw, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

private theorem rawToUnreduced_foldPathToRaw {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) :
    ∀ {b : C.Obj} (n : ℕ) (p : Unreduced.Path C b a)
      (t : (barT ((Bimodule.diagonal C).left a) n b).V),
      rawToUnreducedMap hC (foldPathToRaw a n p t) = tailToUnreduced hC a n b p t
  | _, n, .nil _, t => by
    simp only [foldPathToRaw, LinearMap.smul_apply, LinearMap.comp_apply, map_zsmul,
      rawToUnreducedMap_incl, smul_smul, revSign_mul_self, one_smul]
  | _, n, .cons f p, t => by
    simp only [foldPathToRaw, LinearMap.comp_apply]
    exact (rawToUnreduced_foldPathToRaw hC a (n + 1) p _).trans
      (tailToUnreduced_succ hC a n _ _ p f t)

private theorem rawToUnreduced_comp_unreducedToRaw {C : DGCat k} (hC : ZeroDegNonneg C) :
    rawToUnreducedMap hC ∘ₗ unreducedToRawMap C = LinearMap.id := by
  refine (Unreduced.relations C).linearMap_qext (Finsupp.lhom_ext fun w r => ?_)
  rw [← Finsupp.smul_single_one w r, map_smul, map_smul]
  congr 1
  change rawToUnreducedMap hC (unreducedToRawMap C (Unreduced.tensor C w)) = Unreduced.tensor C w
  rw [unreducedToRawMap_tensor, rawToUnreduced_foldPathToRaw, tailToUnreduced_zero]
  rfl

private theorem unreducedToRaw_tailToUnreduced {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (p : Unreduced.Path C c a)
      (t : (barT ((Bimodule.diagonal C).left a) n c).V),
      unreducedToRawMap C (tailToUnreduced hC a n c p t) = foldPathToRaw a n p t
  | 0, c, p, t => by
    suffices h : unreducedToRawMap C ∘ₗ tailToUnreduced hC a 0 c p = foldPathToRaw a 0 p from
      LinearMap.congr_fun h t
    refine hom_ext_arrow hC fun g => ?_
    change unreducedToRawMap C (tailToUnreduced hC a 0 c p g.val) = foldPathToRaw a 0 p g.val
    rw [tailToUnreduced_zero, unreducedToRawMap_tensor]
    rfl
  | n + 1, c, p, t => by
    suffices h : unreducedToRawMap C ∘ₗ tailToUnreduced hC a (n + 1) c p =
        foldPathToRaw a (n + 1) p from LinearMap.congr_fun h t
    refine barStep_ext fun b u t' => ?_
    let L : (C.Hom b c).V →ₗ[k] Trace.RawChains (Bimodule.diagonal C) :=
      unreducedToRawMap C ∘ₗ tailToUnreduced hC a (n + 1) c p ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b).flip t'
    let R : (C.Hom b c).V →ₗ[k] Trace.RawChains (Bimodule.diagonal C) :=
      foldPathToRaw a (n + 1) p ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b).flip t'
    suffices h' : L = R from LinearMap.congr_fun h' u
    refine hom_ext_arrow hC fun f => ?_
    change unreducedToRawMap C (tailToUnreduced hC a (n + 1) c p
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t')) =
      foldPathToRaw a (n + 1) p (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t')
    rw [tailToUnreduced_succ, unreducedToRaw_tailToUnreduced hC a n b (.cons f p) t']
    rfl

private theorem unreducedToRaw_comp_rawToUnreduced {C : DGCat k} (hC : ZeroDegNonneg C) :
    unreducedToRawMap C ∘ₗ rawToUnreducedMap hC = LinearMap.id := by
  refine GComplex.sum_ext (A := Trace.rawLayerComplex (Bimodule.diagonal C)) fun n x => ?_
  suffices hx : (unreducedToRawMap C ∘ₗ rawToUnreducedMap hC) ∘ₗ
      GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n =
      GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n from
    LinearMap.congr_fun hx x
  refine GComplex.sum_ext (A := fun a => barT ((Bimodule.diagonal C).left a) n a) fun a t => ?_
  change unreducedToRawMap C (rawToUnreducedMap hC
      (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n
        (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) n d) a t))) = _
  rw [rawToUnreducedMap_incl, map_zsmul, unreducedToRaw_tailToUnreduced]
  simp only [foldPathToRaw, LinearMap.smul_apply, LinearMap.comp_apply, smul_smul,
    revSign_mul_self, one_smul]

private theorem foldPathToRaw_mem {C : DGCat k} (a : C.Obj) :
    ∀ {b : C.Obj} (n : ℕ) (p : Unreduced.Path C b a) {h q : ℤ}
      {t : (barT ((Bimodule.diagonal C).left a) n b).V},
      t ∈ (barT ((Bimodule.diagonal C).left a) n b).deg h q →
        foldPathToRaw a n p t ∈
          (Trace.rawComplex (Bimodule.diagonal C)).deg (h - (p.length : ℤ)) (q + (p.weight : ℤ))
  | _, n, .nil _, h, q, t, ht => by
    simp only [foldPathToRaw, Unreduced.Path.length, Unreduced.Path.weight, Nat.cast_zero,
      sub_zero, add_zero, LinearMap.smul_apply, LinearMap.comp_apply]
    exact zsmul_mem (GComplex.sumIncl_mem (Trace.rawLayerComplex (Bimodule.diagonal C)) n
      (GComplex.sumIncl_mem (fun d => barT ((Bimodule.diagonal C).left d) n d) a ht)) (revSign n)
  | _, n, .cons f p, h, q, t, ht => by
    simp only [foldPathToRaw, LinearMap.comp_apply]
    have hmem : barGen C (barT ((Bimodule.diagonal C).left a) n) _ _ f.val t ∈
        (barT ((Bimodule.diagonal C).left a) (n + 1) _).deg (h - 1) (q + (f.weight : ℤ)) := by
      have hf' : f.val ∈ (C.Hom _ _).deg ((-1 : ℤ) + 1) (f.weight : ℤ) := by
        simpa only [neg_add_cancel] using f.homogeneous
      exact barGen_mem (barT ((Bimodule.diagonal C).left a) n) _ _ hf' ht (by omega) (by omega)
    have hrec := foldPathToRaw_mem a (n + 1) p hmem
    have h1 : h - 1 - (p.length : ℤ) = h - ((Unreduced.Path.cons f p).length : ℤ) := by
      simp [Unreduced.Path.length]; omega
    have h2 : q + (f.weight : ℤ) + (p.weight : ℤ) =
        q + ((Unreduced.Path.cons f p).weight : ℤ) := by
      simp [Unreduced.Path.weight]; omega
    rwa [h1, h2] at hrec

/-- Inverse bigraded chain map
`Hochschild.Unreduced.complex C → Trace.rawComplex (Bimodule.diagonal C)`. -/
private def unreducedToRaw {C : DGCat k} (hC : ZeroDegNonneg C) :
    GComplex.Hom (Unreduced.complex C) (Trace.rawComplex (Bimodule.diagonal C)) where
  f := unreducedToRawMap C
  comm := by
    refine LinearMap.ext fun x => ?_
    have hcomm := (rawToUnreduced hC).comm_apply (unreducedToRawMap C x)
    have hid : (rawToUnreduced hC).f (unreducedToRawMap C x) = x :=
      LinearMap.congr_fun (rawToUnreduced_comp_unreducedToRaw hC) x
    rw [hid] at hcomm
    have h2 := congrArg (unreducedToRawMap C) hcomm
    exact h2.symm.trans (LinearMap.congr_fun (unreducedToRaw_comp_rawToUnreduced hC) _)
  deg_le h q := by
    refine Unreduced.degree_le (S := ((Trace.rawComplex (Bimodule.diagonal C)).deg h q).comap
      (unreducedToRawMap C)) fun w hw => ?_
    rcases w with ⟨b, a, g, p⟩
    have hh : -(p.length : ℤ) = h := congrArg Prod.fst hw
    have hq : ((g.weight + p.weight : ℕ) : ℤ) = q := congrArg Prod.snd hw
    rw [Submodule.mem_comap, unreducedToRawMap_tensor]
    have hm := foldPathToRaw_mem a 0 p g.homogeneous
    have h1 : (0 : ℤ) - (p.length : ℤ) = h := by omega
    have h2 : (g.weight : ℤ) + (p.weight : ℤ) = q := by push_cast at hq; omega
    rwa [h1, h2] at hm

private theorem tailToUnreduced_mem_degenerates {C : DGCat k} (hC : ZeroDegNonneg C) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (p : Unreduced.Path C c a), ¬ p.Positive →
      ∀ t : (barT ((Bimodule.diagonal C).left a) n c).V,
        tailToUnreduced hC a n c p t ∈ Unreduced.degenerates C
  | 0, c, p, hp, t => by
    suffices h : (Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a 0 c p = 0 from
      (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h t)
    refine hom_ext_arrow hC fun g => ?_
    change (Unreduced.degenerates C).mkQ (tailToUnreduced hC a 0 c p g.val) = 0
    rw [tailToUnreduced_zero]
    exact Unreduced.normalizedTensor_degenerate C (Unreduced.cyclic C g p) hp
  | n + 1, c, p, hp, t => by
    suffices h : (Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p = 0 from
      (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h t)
    refine barStep_ext fun b u t' => ?_
    let L : (C.Hom b c).V →ₗ[k] Unreduced.Normalized C :=
      (Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p ∘ₗ
        (barGen C (barT ((Bimodule.diagonal C).left a) n) c b).flip t'
    suffices h' : L = 0 from LinearMap.congr_fun h' u
    refine hom_ext_arrow hC fun f => ?_
    change (Unreduced.degenerates C).mkQ
        (tailToUnreduced hC a (n + 1) c p
          (barGen C (barT ((Bimodule.diagonal C).left a) n) c b f.val t')) = 0
    rw [tailToUnreduced_succ]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (tailToUnreduced_mem_degenerates hC a n b (.cons f p) (fun h => hp h.2) t')

private theorem vanishesOnDegenTail_zero {C : DGCat k} (P : Bimodule C C) (a : C.Obj)
    {W : Type} [AddCommGroup W] [Module k W] :
    ∀ (n : ℕ) (c : C.Obj),
      Trace.VanishesOnDegenTail P a n (0 : (barT (P.left a) n c).V →ₗ[k] W)
  | 0, _ => trivial
  | n + 1, _ => ⟨fun _ => rfl, fun _ _ => vanishesOnDegenTail_zero P a n _⟩

private theorem vanishesOnDegenTail_mkQ_tailToUnreduced {C : DGCat k} (hC : ZeroDegNonneg C)
    (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (p : Unreduced.Path C c a),
      Trace.VanishesOnDegenTail (Bimodule.diagonal C) a n
        ((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a n c p)
  | 0, _, _ => trivial
  | n + 1, c, p => by
    refine ⟨fun x => ?_, fun b f => ?_⟩
    · change (Unreduced.degenerates C).mkQ
          (tailToUnreduced hC a (n + 1) c p
            (barGen C (barT ((Bimodule.diagonal C).left a) n) c c (Arrow.unit C c).val x)) = 0
      rw [tailToUnreduced_succ]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (tailToUnreduced_mem_degenerates hC a n c (.cons (Arrow.unit C c) p)
          (by simp [Unreduced.Path.Positive, Arrow.unit]) x)
    · let S : Submodule k (C.Hom b c).V :=
        { carrier := {f | Trace.VanishesOnDegenTail (Bimodule.diagonal C) a n
            (((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p) ∘ₗ
              barGen C (barT ((Bimodule.diagonal C).left a) n) c b f)}
          zero_mem' := by
            have hz : (((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p) ∘ₗ
                barGen C (barT ((Bimodule.diagonal C).left a) n) c b 0) = 0 :=
              LinearMap.ext fun t =>
                (congrArg ((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p)
                  (barGen_zero_left (barT ((Bimodule.diagonal C).left a) n) c b t)).trans
                  (map_zero _)
            exact Trace.VanishesOnDegenTail.congr (Bimodule.diagonal C) hz.symm
              (vanishesOnDegenTail_zero (Bimodule.diagonal C) a n b)
          add_mem' := fun {f₁ f₂} h₁ h₂ => by
            have ha : (((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p) ∘ₗ
                barGen C (barT ((Bimodule.diagonal C).left a) n) c b (f₁ + f₂)) =
                (((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p) ∘ₗ
                  barGen C (barT ((Bimodule.diagonal C).left a) n) c b f₁) +
                (((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p) ∘ₗ
                  barGen C (barT ((Bimodule.diagonal C).left a) n) c b f₂) :=
              LinearMap.ext fun t =>
                (congrArg ((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p)
                  (barGen_add_left (barT ((Bimodule.diagonal C).left a) n) c b f₁ f₂ t)).trans
                  (map_add _ _ _)
            exact Trace.VanishesOnDegenTail.congr (Bimodule.diagonal C) ha.symm
              (Trace.VanishesOnDegenTail.add (Bimodule.diagonal C) h₁ h₂)
          smul_mem' := fun r {f₁} h₁ => by
            have hsmul : ∀ {m : ℕ} {e : C.Obj}
                {g : (barT ((Bimodule.diagonal C).left a) m e).V →ₗ[k] Unreduced.Normalized C},
                Trace.VanishesOnDegenTail (Bimodule.diagonal C) a m g →
                Trace.VanishesOnDegenTail (Bimodule.diagonal C) a m (r • g) := by
              intro m
              induction m with
              | zero => intro _ _ _; trivial
              | succ m ihm =>
                intro e g ⟨hg1, hg2⟩
                exact ⟨fun x => by simp [hg1 x], fun d u => by
                  have hc : (r • g) ∘ₗ barGen C (barT ((Bimodule.diagonal C).left a) m) e d u =
                      r • (g ∘ₗ barGen C (barT ((Bimodule.diagonal C).left a) m) e d u) := rfl
                  exact Trace.VanishesOnDegenTail.congr (Bimodule.diagonal C) hc.symm
                    (ihm (hg2 d u))⟩
            have hs : (((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p) ∘ₗ
                barGen C (barT ((Bimodule.diagonal C).left a) n) c b (r • f₁)) =
                r • (((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p) ∘ₗ
                  barGen C (barT ((Bimodule.diagonal C).left a) n) c b f₁) :=
              LinearMap.ext fun t =>
                (congrArg ((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p)
                  (barGen_smul_left (barT ((Bimodule.diagonal C).left a) n) c b r f₁ t)).trans
                  (map_smul _ r _)
            exact Trace.VanishesOnDegenTail.congr (Bimodule.diagonal C) hs.symm (hsmul h₁) }
      have htop : S = ⊤ := by
        rw [eq_top_iff, ← (C.Hom b c).iSup_deg]
        refine iSup_le fun d => ?_
        intro u hu
        by_cases hh : d.1 = 0
        · by_cases hq : 0 ≤ d.2
          · have hcast : ((d.2.toNat : ℕ) : ℤ) = d.2 := Int.toNat_of_nonneg hq
            let u' : Arrow C b c := ⟨d.2.toNat, u, by rwa [← hh, hcast]⟩
            have heq : (((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a (n + 1) c p) ∘ₗ
                barGen C (barT ((Bimodule.diagonal C).left a) n) c b u'.val) =
                (Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a n b (.cons u' p) := by
              refine LinearMap.ext fun t => ?_
              exact congrArg (Unreduced.degenerates C).mkQ (tailToUnreduced_succ hC a n c b p u' t)
            exact Trace.VanishesOnDegenTail.congr (Bimodule.diagonal C) heq.symm
              (vanishesOnDegenTail_mkQ_tailToUnreduced hC a n b (.cons u' p))
          · rw [hh] at hu
            rw [hC.deg_q_nonneg b c d.2 (lt_of_not_ge hq), Submodule.mem_bot] at hu
            rw [hu]
            exact S.zero_mem
        · rw [hC.deg_h_zero b c d.1 d.2 hh, Submodule.mem_bot] at hu
          rw [hu]
          exact S.zero_mem
      have hfS : f ∈ S := htop.symm ▸ trivial
      exact hfS

open Classical in
/-- Descended linear map `Trace.Chains (Bimodule.diagonal C) → Unreduced.Normalized C`. -/
private def strictToRelativeMap {C : DGCat k} (hC : ZeroDegNonneg C) :
    Trace.Chains (Bimodule.diagonal C) →ₗ[k] Unreduced.Normalized C :=
  DirectSum.toModule k ℕ (Unreduced.Normalized C) fun n =>
    revSign n • DirectSum.toModule k C.Obj (Unreduced.Normalized C) fun a =>
      (Trace.liftNormalizeTail (Bimodule.diagonal C) a n
        ((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a n a (.nil a))
        (vanishesOnDegenTail_mkQ_tailToUnreduced hC a n a (.nil a))).val

private theorem strictToRelativeMap_normalize {C : DGCat k} (hC : ZeroDegNonneg C)
    (z : Trace.RawChains (Bimodule.diagonal C)) :
    strictToRelativeMap hC (Trace.normalize (Bimodule.diagonal C) z) =
      (Unreduced.degenerates C).mkQ (rawToUnreducedMap hC z) := by
  suffices h : strictToRelativeMap hC ∘ₗ Trace.normalize (Bimodule.diagonal C) =
      (Unreduced.degenerates C).mkQ ∘ₗ rawToUnreducedMap hC from LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := Trace.rawLayerComplex (Bimodule.diagonal C)) fun n x => ?_
  suffices hx : (strictToRelativeMap hC ∘ₗ Trace.normalize (Bimodule.diagonal C)) ∘ₗ
        GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n =
      ((Unreduced.degenerates C).mkQ ∘ₗ rawToUnreducedMap hC) ∘ₗ
        GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n from
    LinearMap.congr_fun hx x
  refine GComplex.sum_ext (A := fun a => barT ((Bimodule.diagonal C).left a) n a) fun a t => ?_
  classical
  change strictToRelativeMap hC (Trace.normalize (Bimodule.diagonal C)
      (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n
        (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) n d) a t))) =
    (Unreduced.degenerates C).mkQ (rawToUnreducedMap hC
      (GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) n
        (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) n d) a t)))
  rw [Trace.normalize_incl, Trace.normalizeLayer_incl, rawToUnreducedMap_incl, map_zsmul]
  have hlof : GComplex.sumIncl (Trace.layerComplex (Bimodule.diagonal C)) n
      (DirectSum.lof k C.Obj (fun d => Trace.Tail (Bimodule.diagonal C) d n d) a
        (Trace.normalizeTail (Bimodule.diagonal C) a n a t)) =
      DirectSum.lof k ℕ (Trace.Layer (Bimodule.diagonal C)) n
        (DirectSum.lof k C.Obj (fun d => Trace.Tail (Bimodule.diagonal C) d n d) a
          (Trace.normalizeTail (Bimodule.diagonal C) a n a t)) :=
    lof_dec_irrel _ instDecidableEqNat n _
  rw [hlof]
  simp only [strictToRelativeMap, DirectSum.toModule_lof, LinearMap.smul_apply]
  congr 1
  exact LinearMap.congr_fun
    (Trace.liftNormalizeTail (Bimodule.diagonal C) a n
      ((Unreduced.degenerates C).mkQ ∘ₗ tailToUnreduced hC a n a (.nil a))
      (vanishesOnDegenTail_mkQ_tailToUnreduced hC a n a (.nil a))).property t

/-- Bigraded chain map from strict normalized diagonal Hochschild chains to relative normalized
Hochschild chains. -/
private def strictToRelative {C : DGCat k} [ScalarWeightZero C] (hC : ZeroDegNonneg C) :
    GComplex.Hom (Trace.complex (Bimodule.diagonal C)) (Unreduced.relativeComplex C) where
  f := strictToRelativeMap hC
  comm := by
    refine LinearMap.ext ((Trace.normalize_surjective (Bimodule.diagonal C)).forall.2 fun z => ?_)
    let z' : (Trace.rawComplex (Bimodule.diagonal C)).V := z
    have hcommN : (Trace.complex (Bimodule.diagonal C)).d
        (Trace.normalize (Bimodule.diagonal C) z') =
        Trace.normalize (Bimodule.diagonal C) ((Trace.rawComplex (Bimodule.diagonal C)).d z') :=
      ((Trace.normalizeChainHom (Bimodule.diagonal C)).comm_apply z').symm
    have hstep : ∀ w : (Trace.rawComplex (Bimodule.diagonal C)).V,
        strictToRelativeMap hC (Trace.normalize (Bimodule.diagonal C) w) =
          (Unreduced.mkQHom C).f ((rawToUnreduced hC).f w) := fun w =>
      (strictToRelativeMap_normalize hC w).trans (LinearMap.congr_fun (Unreduced.mkQHom_f C) _).symm
    calc
      strictToRelativeMap hC
          ((Trace.complex (Bimodule.diagonal C)).d (Trace.normalize (Bimodule.diagonal C) z'))
        = strictToRelativeMap hC (Trace.normalize (Bimodule.diagonal C)
            ((Trace.rawComplex (Bimodule.diagonal C)).d z')) :=
          congrArg (strictToRelativeMap hC) hcommN
      _ = (Unreduced.mkQHom C).f
            ((rawToUnreduced hC).f ((Trace.rawComplex (Bimodule.diagonal C)).d z')) :=
          hstep _
      _ = (Unreduced.mkQHom C).f ((Unreduced.complex C).d ((rawToUnreduced hC).f z')) :=
          congrArg (Unreduced.mkQHom C).f ((rawToUnreduced hC).comm_apply z')
      _ = (Unreduced.relativeComplex C).d ((Unreduced.mkQHom C).f ((rawToUnreduced hC).f z')) :=
          (Unreduced.mkQHom C).comm_apply _
      _ = (Unreduced.relativeComplex C).d
            (strictToRelativeMap hC (Trace.normalize (Bimodule.diagonal C) z')) :=
          congrArg (Unreduced.relativeComplex C).d (hstep z').symm
  deg_le h q x hx := by
    obtain ⟨z, hz, rfl⟩ := (Trace.normalizeChainHom (Bimodule.diagonal C)).surjective_deg
      (Trace.normalize_surjective (Bimodule.diagonal C)) hx
    have hnorm : strictToRelativeMap hC ((Trace.normalizeChainHom (Bimodule.diagonal C)).f z) =
        (Unreduced.mkQHom C).f ((rawToUnreduced hC).f z) :=
      (strictToRelativeMap_normalize hC z).trans
        (LinearMap.congr_fun (Unreduced.mkQHom_f C) _).symm
    exact Submodule.mem_comap.2
      (hnorm.symm ▸ (Unreduced.mkQHom C).deg_le h q ((rawToUnreduced hC).deg_le h q hz))

private theorem normalize_foldPathToRaw_of_tail_zero {C : DGCat k} (a : C.Obj) :
    ∀ {b : C.Obj} (n : ℕ) (p : Unreduced.Path C b a)
      (t : (barT ((Bimodule.diagonal C).left a) n b).V),
      Trace.normalizeTail (Bimodule.diagonal C) a n b t = 0 →
        Trace.normalize (Bimodule.diagonal C) (foldPathToRaw a n p t) = 0
  | _, n, .nil _, t, ht => by
    simp only [foldPathToRaw, LinearMap.smul_apply, LinearMap.comp_apply, map_zsmul,
      Trace.normalize_incl, Trace.normalizeLayer_incl, ht, map_zero, smul_zero]
  | _, n, .cons f p, t, ht => by
    simp only [foldPathToRaw, LinearMap.comp_apply]
    refine normalize_foldPathToRaw_of_tail_zero a (n + 1) p _ ?_
    refine (Trace.normalizeTail_gen (Bimodule.diagonal C) a n _ _ f.val t).trans ?_
    rw [ht]
    simp only [Trace.prepend, TensorProduct.tmul_zero, map_zero]

private theorem normalize_foldPathToRaw_of_not_positive {C : DGCat k} [ScalarWeightZero C]
    (a : C.Obj) :
    ∀ {b : C.Obj} (n : ℕ) (p : Unreduced.Path C b a), ¬ p.Positive →
      ∀ t : (barT ((Bimodule.diagonal C).left a) n b).V,
        Trace.normalize (Bimodule.diagonal C) (foldPathToRaw a n p t) = 0
  | _, _, .nil _, hp, _ => (hp trivial).elim
  | b, n, @Unreduced.Path.cons _ _ _ _ c _ f p, hp, t => by
    by_cases hf : 0 < f.weight
    · exact normalize_foldPathToRaw_of_not_positive a (n + 1) p (fun h => hp ⟨hf, h⟩) _
    · have hf0 : f.weight = 0 := Nat.eq_zero_of_not_pos hf
      simp only [foldPathToRaw, LinearMap.comp_apply]
      refine normalize_foldPathToRaw_of_tail_zero a (n + 1) p _ ?_
      refine (Trace.normalizeTail_gen (Bimodule.diagonal C) a n b c f.val t).trans ?_
      by_cases hbc : b = c
      · subst hbc
        obtain ⟨r, hr⟩ := ScalarWeightZero.exists_smul_id f hf0
        rw [hr]
        simp only [Trace.prepend, map_smul, Trace.reduce_id, smul_zero, TensorProduct.zero_tmul,
          map_zero]
      · rw [ScalarWeightZero.zero_of_ne hbc f hf0]
        simp only [Trace.prepend, map_zero, TensorProduct.zero_tmul, map_zero]

private theorem degenerates_le_ker_normalize_unreducedToRaw {C : DGCat k} [ScalarWeightZero C] :
    Unreduced.degenerates C ≤
      LinearMap.ker (Trace.normalize (Bimodule.diagonal C) ∘ₗ unreducedToRawMap C) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, hp, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, unreducedToRawMap_tensor]
  exact normalize_foldPathToRaw_of_not_positive w.endObj 0 w.path hp w.coeff.val

/-- Inverse linear map `Unreduced.Normalized C → Trace.Chains (Bimodule.diagonal C)`. -/
private def relativeToStrictMap (C : DGCat k) [ScalarWeightZero C] :
    Unreduced.Normalized C →ₗ[k] Trace.Chains (Bimodule.diagonal C) :=
  (Unreduced.degenerates C).liftQ
    (Trace.normalize (Bimodule.diagonal C) ∘ₗ unreducedToRawMap C)
    degenerates_le_ker_normalize_unreducedToRaw

private theorem relativeToStrictMap_mkQ (C : DGCat k) [ScalarWeightZero C]
    (x : Unreduced.Chains C) :
    relativeToStrictMap C ((Unreduced.degenerates C).mkQ x) =
      Trace.normalize (Bimodule.diagonal C) (unreducedToRawMap C x) := rfl

/-- Inverse bigraded chain map from relative normalized Hochschild chains to strict normalized
diagonal Hochschild chains. -/
private def relativeToStrict {C : DGCat k} [ScalarWeightZero C] (hC : ZeroDegNonneg C) :
    GComplex.Hom (Unreduced.relativeComplex C) (Trace.complex (Bimodule.diagonal C)) where
  f := relativeToStrictMap C
  comm := by
    refine LinearMap.ext ((Unreduced.degenerates C).mkQ_surjective.forall.2 fun x => ?_)
    let x' : (Unreduced.complex C).V := x
    have hstep : ∀ u : (Unreduced.complex C).V,
        relativeToStrictMap C ((Unreduced.mkQHom C).f u) =
          (Trace.normalizeChainHom (Bimodule.diagonal C)).f ((unreducedToRaw hC).f u) := fun u => by
      rw [LinearMap.congr_fun (Unreduced.mkQHom_f C) u]
      exact relativeToStrictMap_mkQ C u
    have hmk : (Unreduced.degenerates C).mkQ x' = (Unreduced.mkQHom C).f x' :=
      (LinearMap.congr_fun (Unreduced.mkQHom_f C) x').symm
    calc
      relativeToStrictMap C ((Unreduced.relativeComplex C).d ((Unreduced.degenerates C).mkQ x'))
        = relativeToStrictMap C ((Unreduced.relativeComplex C).d ((Unreduced.mkQHom C).f x')) :=
          congrArg (fun y => relativeToStrictMap C ((Unreduced.relativeComplex C).d y)) hmk
      _ = relativeToStrictMap C ((Unreduced.mkQHom C).f ((Unreduced.complex C).d x')) :=
          congrArg (relativeToStrictMap C) ((Unreduced.mkQHom C).comm_apply x').symm
      _ = (Trace.normalizeChainHom (Bimodule.diagonal C)).f
            ((unreducedToRaw hC).f ((Unreduced.complex C).d x')) :=
          hstep _
      _ = (Trace.normalizeChainHom (Bimodule.diagonal C)).f
            ((Trace.rawComplex (Bimodule.diagonal C)).d ((unreducedToRaw hC).f x')) :=
          congrArg (Trace.normalizeChainHom (Bimodule.diagonal C)).f
            ((unreducedToRaw hC).comm_apply x')
      _ = (Trace.complex (Bimodule.diagonal C)).d
            ((Trace.normalizeChainHom (Bimodule.diagonal C)).f ((unreducedToRaw hC).f x')) :=
          (Trace.normalizeChainHom (Bimodule.diagonal C)).comm_apply _
      _ = (Trace.complex (Bimodule.diagonal C)).d
            (relativeToStrictMap C ((Unreduced.degenerates C).mkQ x')) :=
          congrArg (Trace.complex (Bimodule.diagonal C)).d
            ((hstep x').symm.trans (congrArg (relativeToStrictMap C) hmk.symm))
  deg_le h q y hy := by
    have hsurj : Function.Surjective (Unreduced.mkQHom C).f := by
      rw [Unreduced.mkQHom_f]
      exact (Unreduced.degenerates C).mkQ_surjective
    obtain ⟨x, hx, rfl⟩ := (Unreduced.mkQHom C).surjective_deg hsurj hy
    have hmk : relativeToStrictMap C ((Unreduced.mkQHom C).f x) =
        (Trace.normalizeChainHom (Bimodule.diagonal C)).f ((unreducedToRaw hC).f x) := by
      rw [LinearMap.congr_fun (Unreduced.mkQHom_f C) x]
      exact relativeToStrictMap_mkQ C x
    exact Submodule.mem_comap.2
      (hmk.symm ▸ (Trace.normalizeChainHom (Bimodule.diagonal C)).deg_le h q
        ((unreducedToRaw hC).deg_le h q hx))

private theorem strictToRelative_comp_relativeToStrict {C : DGCat k} [ScalarWeightZero C]
    (hC : ZeroDegNonneg C) :
    (strictToRelative hC).comp (relativeToStrict hC) =
      GComplex.Hom.id (Unreduced.relativeComplex C) := by
  refine GComplex.Hom.ext (LinearMap.ext ((Unreduced.degenerates C).mkQ_surjective.forall.2
    fun x => ?_))
  change strictToRelativeMap hC (relativeToStrictMap C ((Unreduced.degenerates C).mkQ x)) =
    (Unreduced.degenerates C).mkQ x
  rw [relativeToStrictMap_mkQ, strictToRelativeMap_normalize hC,
    show rawToUnreducedMap hC (unreducedToRawMap C x) = x from
      LinearMap.congr_fun (rawToUnreduced_comp_unreducedToRaw hC) x]

private theorem relativeToStrict_comp_strictToRelative {C : DGCat k} [ScalarWeightZero C]
    (hC : ZeroDegNonneg C) :
    (relativeToStrict hC).comp (strictToRelative hC) =
      GComplex.Hom.id (Trace.complex (Bimodule.diagonal C)) := by
  refine GComplex.Hom.ext (LinearMap.ext
    ((Trace.normalize_surjective (Bimodule.diagonal C)).forall.2 fun z => ?_))
  change relativeToStrictMap C (strictToRelativeMap hC (Trace.normalize (Bimodule.diagonal C) z)) =
    Trace.normalize (Bimodule.diagonal C) z
  rw [strictToRelativeMap_normalize hC, relativeToStrictMap_mkQ,
    show unreducedToRawMap C (rawToUnreducedMap hC z) = z from
      LinearMap.congr_fun (unreducedToRaw_comp_rawToUnreduced hC) z]

private theorem strictToRelative_insertZero {C : DGCat k} [ScalarWeightZero C]
    (hC : ZeroDegNonneg C) (a : C.Obj) (g : Arrow C a a) :
    (strictToRelative hC).f (Trace.insertZero (Bimodule.diagonal C) a g.val) =
      Unreduced.normalizedTensor C (Unreduced.cyclic C g (.nil a)) := by
  let z₀ : Trace.RawChains (Bimodule.diagonal C) :=
    GComplex.sumIncl (Trace.rawLayerComplex (Bimodule.diagonal C)) 0
      (GComplex.sumIncl (fun d => barT ((Bimodule.diagonal C).left d) 0 d) a g.val)
  have hnorm : Trace.normalize (Bimodule.diagonal C) z₀ =
      Trace.insertZero (Bimodule.diagonal C) a g.val := by
    rw [Trace.normalize_incl, Trace.normalizeLayer_incl, Trace.insertZero_eq_sumIncl]
    rfl
  change strictToRelativeMap hC (Trace.insertZero (Bimodule.diagonal C) a g.val) = _
  rw [← hnorm, strictToRelativeMap_normalize hC, rawToUnreducedMap_incl, revSign, one_smul,
    tailToUnreduced_zero]
  rfl

/-! ### Functorial strict isomorphism on diagonal traces -/

/-- The canonical diagonal bimodule coefficient map induced by a dg functor. -/
private def diagonalPushCoeff {C D : DGCat k} (F : DGFunctor C D) :
    Bimodule.Hom (Bimodule.diagonal C)
      (((Bimodule.diagonal D).restrictSource F).restrictTarget F) where
  app a b := F.map a b
  natural_right a b d x f := F.map_comp a b d f x
  natural_left c d e g x := F.map_comp c d e x g

private theorem pushHom_diagonal_eq_id_of_eq {C : DGCat k} {H : DGFunctor C C}
    (hH : H = DGFunctor.id C)
    (ψ : Bimodule.Hom (Bimodule.diagonal C)
      (((Bimodule.diagonal C).restrictSource H).restrictTarget H))
    (happ : ∀ a b, (ψ.app a b).f = (H.map a b).f) :
    Trace.pushHom ψ = GComplex.Hom.id (Trace.complex (Bimodule.diagonal C)) := by
  subst hH
  have hψ : ψ = Trace.idPushCoefficient (Bimodule.diagonal C) := by
    cases ψ with
    | mk app nr nl =>
      congr 1
      funext a b
      exact GComplex.Hom.ext (happ a b)
  rw [hψ, Trace.pushHom_id]

private theorem pushHom_diagonal_comp_inverse {C D : DGCat k} (F : DGFunctor C D)
    (G : DGFunctor D C) (hGF : G.compFunctor F = DGFunctor.id C) :
    (Trace.pushHom (diagonalPushCoeff G)).comp (Trace.pushHom (diagonalPushCoeff F)) =
      GComplex.Hom.id (Trace.complex (Bimodule.diagonal C)) := by
  rw [← Trace.pushHom_comp]
  exact pushHom_diagonal_eq_id_of_eq hGF _ fun _ _ => rfl

/-- Any two mutually inverse chain maps give a `GComplex.DeformationRetract` with zero homotopy. -/
private def deformationRetractOfInverse {A B : GComplex k} (φ : GComplex.Hom A B)
    (ψ : GComplex.Hom B A) (hφψ : φ.comp ψ = GComplex.Hom.id B)
    (hψφ : ψ.comp φ = GComplex.Hom.id A) : GComplex.DeformationRetract A B where
  project := φ
  embed := ψ
  homotopy := 0
  homotopy_deg _ := zero_mem _
  project_include x := LinearMap.congr_fun (congrArg GComplex.Hom.f hφψ) x
  contract x := by
    rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero,
      show ψ.f (φ.f x) = x from LinearMap.congr_fun (congrArg GComplex.Hom.f hψφ) x, sub_self]

/-- Mutually inverse chain maps are quasi-isomorphisms over any commutative ring. -/
private theorem quasiIso_of_inverse {A B : GComplex k} (φ : GComplex.Hom A B)
    (ψ : GComplex.Hom B A) (hφψ : φ.comp ψ = GComplex.Hom.id B)
    (hψφ : ψ.comp φ = GComplex.Hom.id A) : φ.QuasiIso :=
  (deformationRetractOfInverse φ ψ hφψ hψφ).project_quasiIso

private theorem deg_eq_bot_of_inverse {A B : GComplex k} (φ : GComplex.Hom A B)
    (ψ : GComplex.Hom B A) (hψφ : ψ.comp φ = GComplex.Hom.id A)
    {h q : ℤ} (hB : B.deg h q = ⊥) : A.deg h q = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hφx : φ.f x ∈ B.deg h q := φ.deg_le h q hx
  rw [hB, Submodule.mem_bot] at hφx
  have hinv : ψ.f (φ.f x) = x := LinearMap.congr_fun (congrArg GComplex.Hom.f hψφ) x
  rw [Submodule.mem_bot, ← hinv, hφx, map_zero]

private theorem quasiIsomorphic_of_quasiIso {A B : GComplex k} {φ : GComplex.Hom A B}
    (hφ : φ.QuasiIso) : A.QuasiIsomorphic B :=
  ⟨A, GComplex.Hom.id A, φ,
    (GComplex.DeformationRetract.id A).project_quasiIso, hφ⟩

end StrictHochschildIso

/-! ### Section 2: Matching disk and foam strict diagonal trace comparisons (`CommRing k`) -/

section MatchingComparisons

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

private theorem matchingDisk_zeroDegNonneg : ZeroDegNonneg (matchingDisk hT r) where
  d_eq_zero _ _ := rfl
  deg_h_zero _ _ h _ hh := by
    change (if h = 0 then Arc₀.homDeg hT _ _ _ else ⊥) = ⊥
    exact ite_eq_right hh
  deg_q_nonneg _ _ q hq := by
    change (if (0 : ℤ) = 0 then Arc₀.homDeg hT _ _ q else ⊥) = ⊥
    rw [ite_eq_left rfl]
    exact homDeg_neg hT _ _ hq

private theorem foam_arc_foam_compFunctor :
    (fromArcDGOn P hT (Matching.toArc P k r)).compFunctor (noncrossingDGComparison P hT r) =
      DGFunctor.id (foamMatchingDisk (k := k) P r) := by
  unfold DGFunctor.compFunctor DGFunctor.id
  change DGFunctor.mk (fun a => a) _ _ _ = DGFunctor.mk (fun a => a) _ _ _
  congr 1
  funext a b
  exact GComplex.Hom.ext (LinearMap.ext (fromArcDGOn_toArcDGOn P hT (Matching.toArc P k r) a b))

private theorem arc_foam_arc_compFunctor :
    (noncrossingDGComparison P hT r).compFunctor (fromArcDGOn P hT (Matching.toArc P k r)) =
      DGFunctor.id (matchingDisk hT r) := by
  unfold DGFunctor.compFunctor DGFunctor.id
  change DGFunctor.mk (fun a => a) _ _ _ = DGFunctor.mk (fun a => a) _ _ _
  congr 1
  funext a b
  exact GComplex.Hom.ext (LinearMap.ext (toArcDGOn_fromArcDGOn P hT (Matching.toArc P k r) a b))

/-- Strict bigraded chain isomorphism from raw strict diagonal Hochschild chains of
`matchingDisk hT r` to `unreducedComplex hT r` (paper X, lines 3980–3984). -/
def strictMatchingRawToUnreduced :
    GComplex.Hom (Trace.rawComplex (Bimodule.diagonal (matchingDisk hT r)))
      (unreducedComplex hT r) :=
  rawToUnreduced (matchingDisk_zeroDegNonneg hT r)

/-- Inverse strict bigraded chain isomorphism from `unreducedComplex hT r` to raw strict diagonal
Hochschild chains of `matchingDisk hT r` (paper X, lines 3980–3984). -/
def unreducedToStrictMatchingRaw :
    GComplex.Hom (unreducedComplex hT r)
      (Trace.rawComplex (Bimodule.diagonal (matchingDisk hT r))) :=
  unreducedToRaw (matchingDisk_zeroDegNonneg hT r)

/-- Left inverse law for the raw strict diagonal trace comparison on `matchingDisk hT r`. -/
theorem strictMatchingRawToUnreduced_comp_inv :
    (strictMatchingRawToUnreduced hT r).comp (unreducedToStrictMatchingRaw hT r) =
      GComplex.Hom.id (unreducedComplex hT r) :=
  GComplex.Hom.ext (rawToUnreduced_comp_unreducedToRaw (matchingDisk_zeroDegNonneg hT r))

/-- Right inverse law for the raw strict diagonal trace comparison on `matchingDisk hT r`. -/
theorem unreducedToStrictMatchingRaw_comp :
    (unreducedToStrictMatchingRaw hT r).comp (strictMatchingRawToUnreduced hT r) =
      GComplex.Hom.id (Trace.rawComplex (Bimodule.diagonal (matchingDisk hT r))) :=
  GComplex.Hom.ext (unreducedToRaw_comp_rawToUnreduced (matchingDisk_zeroDegNonneg hT r))

/-- `strictMatchingRawToUnreduced` is a quasi-isomorphism over any commutative ring `k`. -/
theorem strictMatchingRawToUnreduced_quasiIso :
    (strictMatchingRawToUnreduced hT r).QuasiIso :=
  quasiIso_of_inverse (strictMatchingRawToUnreduced hT r) (unreducedToStrictMatchingRaw hT r)
    (strictMatchingRawToUnreduced_comp_inv hT r) (unreducedToStrictMatchingRaw_comp hT r)

/-- `unreducedToStrictMatchingRaw` is a quasi-isomorphism over any commutative ring `k`. -/
theorem unreducedToStrictMatchingRaw_quasiIso :
    (unreducedToStrictMatchingRaw hT r).QuasiIso :=
  quasiIso_of_inverse (unreducedToStrictMatchingRaw hT r) (strictMatchingRawToUnreduced hT r)
    (unreducedToStrictMatchingRaw_comp hT r) (strictMatchingRawToUnreduced_comp_inv hT r)

/-- Strict bigraded chain isomorphism from
`Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))` to
`Gl2.Annular.normalizedComplex hT r` (paper X, Proposition 7.2(1), lines 3980–3993). -/
def strictMatchingTraceComparison :
    GComplex.Hom (Trace.complex (Bimodule.diagonal (matchingDisk hT r)))
      (normalizedComplex hT r) :=
  strictToRelative (matchingDisk_zeroDegNonneg hT r)

/-- Inverse strict bigraded chain isomorphism from `Gl2.Annular.normalizedComplex hT r` to
`Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))` (paper X, lines 3980–3993). -/
def strictMatchingTraceComparisonInv :
    GComplex.Hom (normalizedComplex hT r)
      (Trace.complex (Bimodule.diagonal (matchingDisk hT r))) :=
  relativeToStrict (matchingDisk_zeroDegNonneg hT r)

/-- `strictMatchingTraceComparison` and `strictMatchingTraceComparisonInv` compose to the identity
on `normalizedComplex hT r`. -/
theorem strictMatchingTraceComparison_comp_inv :
    (strictMatchingTraceComparison hT r).comp (strictMatchingTraceComparisonInv hT r) =
      GComplex.Hom.id (normalizedComplex hT r) :=
  strictToRelative_comp_relativeToStrict (matchingDisk_zeroDegNonneg hT r)

/-- `strictMatchingTraceComparisonInv` and `strictMatchingTraceComparison` compose to the identity
on `Trace.complex (Bimodule.diagonal (matchingDisk hT r))`. -/
theorem strictMatchingTraceComparisonInv_comp :
    (strictMatchingTraceComparisonInv hT r).comp (strictMatchingTraceComparison hT r) =
      GComplex.Hom.id (Trace.complex (Bimodule.diagonal (matchingDisk hT r))) :=
  relativeToStrict_comp_strictToRelative (matchingDisk_zeroDegNonneg hT r)

/-- Normalization on strict diagonal matching chains intertwines the raw and normalized
comparisons into `unreducedMkQ hT r`. -/
theorem strictMatchingTraceComparison_comp_normalize :
    (strictMatchingTraceComparison hT r).comp
        (Trace.normalizeChainHom (Bimodule.diagonal (matchingDisk hT r))) =
      (unreducedMkQ hT r).comp (strictMatchingRawToUnreduced hT r) := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  change strictToRelativeMap (matchingDisk_zeroDegNonneg hT r)
      (Trace.normalize (Bimodule.diagonal (matchingDisk hT r)) z) =
    (Unreduced.mkQHom (matchingDisk hT r)).f (rawToUnreducedMap (matchingDisk_zeroDegNonneg hT r) z)
  rw [Unreduced.mkQHom_f]
  exact strictToRelativeMap_normalize (matchingDisk_zeroDegNonneg hT r) z

/-- `strictMatchingTraceComparison` is a quasi-isomorphism over any commutative ring `k`. -/
theorem strictMatchingTraceComparison_quasiIso :
    (strictMatchingTraceComparison hT r).QuasiIso :=
  quasiIso_of_inverse (strictMatchingTraceComparison hT r) (strictMatchingTraceComparisonInv hT r)
    (strictMatchingTraceComparison_comp_inv hT r) (strictMatchingTraceComparisonInv_comp hT r)

/-- `strictMatchingTraceComparisonInv` is a quasi-isomorphism over any commutative ring `k`. -/
theorem strictMatchingTraceComparisonInv_quasiIso :
    (strictMatchingTraceComparisonInv hT r).QuasiIso :=
  quasiIso_of_inverse (strictMatchingTraceComparisonInv hT r) (strictMatchingTraceComparison hT r)
    (strictMatchingTraceComparisonInv_comp hT r) (strictMatchingTraceComparison_comp_inv hT r)

/-- Strict functorial pushforward isomorphism from the diagonal foam matching trace to the
diagonal arc matching trace (paper X, lines 3982–3993). -/
def strictFoamToArcTrace :
    GComplex.Hom (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r)))
      (Trace.complex (Bimodule.diagonal (matchingDisk hT r))) :=
  Trace.pushHom (diagonalPushCoeff (noncrossingDGComparison P hT r))

/-- Inverse strict functorial pushforward isomorphism from the diagonal arc matching trace to the
diagonal foam matching trace (paper X, lines 3982–3993). -/
def strictArcToFoamTrace :
    GComplex.Hom (Trace.complex (Bimodule.diagonal (matchingDisk hT r)))
      (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))) :=
  Trace.pushHom (diagonalPushCoeff (fromArcDGOn P hT (Matching.toArc P k r)))

/-- `strictArcToFoamTrace` is a left inverse to `strictFoamToArcTrace`. -/
theorem strictArcToFoamTrace_comp :
    (strictArcToFoamTrace hT r).comp (strictFoamToArcTrace hT r) =
      GComplex.Hom.id (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))) :=
  pushHom_diagonal_comp_inverse (noncrossingDGComparison P hT r)
    (fromArcDGOn P hT (Matching.toArc P k r)) (foam_arc_foam_compFunctor hT r)

/-- `strictFoamToArcTrace` is a left inverse to `strictArcToFoamTrace`. -/
theorem strictFoamToArcTrace_comp :
    (strictFoamToArcTrace hT r).comp (strictArcToFoamTrace hT r) =
      GComplex.Hom.id (Trace.complex (Bimodule.diagonal (matchingDisk hT r))) :=
  pushHom_diagonal_comp_inverse (fromArcDGOn P hT (Matching.toArc P k r))
    (noncrossingDGComparison P hT r) (arc_foam_arc_compFunctor hT r)

/-- Strict bigraded chain isomorphism from
`Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` to
`Gl2.Annular.normalizedComplex hT r` (paper X, Proposition 7.2(1), lines 3980–3993). -/
def strictFoamTraceComparison :
    GComplex.Hom (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r)))
      (normalizedComplex hT r) :=
  (strictMatchingTraceComparison hT r).comp (strictFoamToArcTrace hT r)

/-- Inverse strict bigraded chain isomorphism from `Gl2.Annular.normalizedComplex hT r` to
`Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` (paper X, lines 3980–3993). -/
def strictFoamTraceComparisonInv :
    GComplex.Hom (normalizedComplex hT r)
      (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))) :=
  (strictArcToFoamTrace hT r).comp (strictMatchingTraceComparisonInv hT r)

/-- `strictFoamTraceComparison` and `strictFoamTraceComparisonInv` compose to the identity on
`normalizedComplex hT r`. -/
theorem strictFoamTraceComparison_comp_inv :
    (strictFoamTraceComparison hT r).comp (strictFoamTraceComparisonInv hT r) =
      GComplex.Hom.id (normalizedComplex hT r) := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  have h1 : (strictFoamToArcTrace hT r).f
      ((strictArcToFoamTrace hT r).f ((strictMatchingTraceComparisonInv hT r).f x)) =
      (strictMatchingTraceComparisonInv hT r).f x :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f (strictFoamToArcTrace_comp hT r)) _
  have h2 : (strictMatchingTraceComparison hT r).f
      ((strictMatchingTraceComparisonInv hT r).f x) = x :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f (strictMatchingTraceComparison_comp_inv hT r)) x
  change (strictMatchingTraceComparison hT r).f
      ((strictFoamToArcTrace hT r).f
        ((strictArcToFoamTrace hT r).f ((strictMatchingTraceComparisonInv hT r).f x))) = x
  rw [h1, h2]

/-- `strictFoamTraceComparisonInv` and `strictFoamTraceComparison` compose to the identity on
`Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))`. -/
theorem strictFoamTraceComparisonInv_comp :
    (strictFoamTraceComparisonInv hT r).comp (strictFoamTraceComparison hT r) =
      GComplex.Hom.id (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))) := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  have h1 : (strictMatchingTraceComparisonInv hT r).f
      ((strictMatchingTraceComparison hT r).f ((strictFoamToArcTrace hT r).f x)) =
      (strictFoamToArcTrace hT r).f x :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f (strictMatchingTraceComparisonInv_comp hT r)) _
  have h2 : (strictArcToFoamTrace hT r).f ((strictFoamToArcTrace hT r).f x) = x :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f (strictArcToFoamTrace_comp hT r)) x
  change (strictArcToFoamTrace hT r).f
      ((strictMatchingTraceComparisonInv hT r).f
        ((strictMatchingTraceComparison hT r).f ((strictFoamToArcTrace hT r).f x))) = x
  rw [h1, h2]

/-- `strictFoamTraceComparison` is a quasi-isomorphism over any commutative ring `k`. -/
theorem strictFoamTraceComparison_quasiIso :
    (strictFoamTraceComparison hT r).QuasiIso :=
  quasiIso_of_inverse (strictFoamTraceComparison hT r) (strictFoamTraceComparisonInv hT r)
    (strictFoamTraceComparison_comp_inv hT r) (strictFoamTraceComparisonInv_comp hT r)

/-- `strictFoamTraceComparisonInv` is a quasi-isomorphism over any commutative ring `k`. -/
theorem strictFoamTraceComparisonInv_quasiIso :
    (strictFoamTraceComparisonInv hT r).QuasiIso :=
  quasiIso_of_inverse (strictFoamTraceComparisonInv hT r) (strictFoamTraceComparison hT r)
    (strictFoamTraceComparisonInv_comp hT r) (strictFoamTraceComparison_comp_inv hT r)

/-! ### Chain support and length-zero identity insertion compatibility -/

/-- Strict diagonal matching chains are supported in homological degrees `h ≤ 0`. -/
theorem strictMatchingTrace_deg_h {h q : ℤ} (hh : 0 < h) :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).deg h q = ⊥ :=
  deg_eq_bot_of_inverse (strictMatchingTraceComparison hT r)
    (strictMatchingTraceComparisonInv hT r) (strictMatchingTraceComparisonInv_comp hT r)
    (normalizedComplex_degree_h hT r hh)

/-- Strict diagonal matching chains are supported in combined degrees `δ = h + q ≥ 0`. -/
theorem strictMatchingTrace_deg_delta {h q : ℤ} (hq : h + q < 0) :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).deg h q = ⊥ :=
  deg_eq_bot_of_inverse (strictMatchingTraceComparison hT r)
    (strictMatchingTraceComparisonInv hT r) (strictMatchingTraceComparisonInv_comp hT r)
    (normalizedComplex_degree_delta hT r hq)

include hT in
/-- Strict diagonal matching foam chains are supported in homological degrees `h ≤ 0`. -/
theorem strictFoamTrace_deg_h {h q : ℤ} (hh : 0 < h) :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).deg h q = ⊥ :=
  deg_eq_bot_of_inverse (strictFoamTraceComparison hT r)
    (strictFoamTraceComparisonInv hT r) (strictFoamTraceComparisonInv_comp hT r)
    (normalizedComplex_degree_h hT r hh)

include hT in
/-- Strict diagonal matching foam chains are supported in combined degrees `δ = h + q ≥ 0`. -/
theorem strictFoamTrace_deg_delta {h q : ℤ} (hq : h + q < 0) :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).deg h q = ⊥ :=
  deg_eq_bot_of_inverse (strictFoamTraceComparison hT r)
    (strictFoamTraceComparisonInv hT r) (strictFoamTraceComparisonInv_comp hT r)
    (normalizedComplex_degree_delta hT r hq)

/-- Length-zero insertion of a matching identity into
`Trace.complex (Bimodule.diagonal (matchingDisk hT r))` maps under `strictMatchingTraceComparison`
to the named matching identity tensor in `normalizedComplex hT r`
(paper X, lines 1757–1762, 3980–3984). -/
theorem strictMatchingTraceComparison_insertZero (a : Matching m) :
    (strictMatchingTraceComparison hT r).f
        ((Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
          ((matchingDisk hT r).id a)) =
      (normalizedInsert hT r).f
        (Hochschild.tensor (matchingDisk hT r) (identityWord (matchingDisk hT r) a)) := by
  let a' : (matchingDisk hT r).Obj := a
  refine (strictToRelative_insertZero (matchingDisk_zeroDegNonneg hT r) a'
    (Arrow.unit (matchingDisk hT r) a')).trans ?_
  change (Unreduced.degenerates (matchingDisk hT r)).mkQ
      (Unreduced.tensor (matchingDisk hT r)
        (Unreduced.cyclic (matchingDisk hT r) (Arrow.unit (matchingDisk hT r) a') (.nil a'))) =
    (Unreduced.degenerates (matchingDisk hT r)).mkQ
      (Unreduced.insert (matchingDisk hT r)
        (Hochschild.tensor (matchingDisk hT r) (identityWord (matchingDisk hT r) a')))
  rw [Unreduced.insert_tensor]
  rfl

/-- Length-zero insertion of a matching foam identity into
`Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` maps under `strictFoamTraceComparison`
to the same named matching identity tensor in `normalizedComplex hT r`
(paper X, lines 1757–1762). -/
theorem strictFoamTraceComparison_insertZero (a : Matching m) :
    (strictFoamTraceComparison hT r).f
        ((Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).f
          ((foamMatchingDisk (k := k) P r).id a)) =
      (normalizedInsert hT r).f
        (Hochschild.tensor (matchingDisk hT r) (identityWord (matchingDisk hT r) a)) := by
  change (strictMatchingTraceComparison hT r).f
      ((strictFoamToArcTrace hT r).f
        (Trace.insertZero (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a
          ((foamMatchingDisk (k := k) P r).id a))) = _
  rw [strictFoamToArcTrace, Trace.pushHom_insertZero]
  change (strictMatchingTraceComparison hT r).f
      (Trace.insertZero (Bimodule.diagonal (matchingDisk hT r)) a
        (((noncrossingDGComparison P hT r).map a a).f ((foamMatchingDisk (k := k) P r).id a))) = _
  rw [(noncrossingDGComparison P hT r).map_id a]
  exact strictMatchingTraceComparison_insertZero hT r a

/-- Matching identities inserted via `Trace.insertZeroHom` lie in bidegree `(0, 0)`. -/
theorem strictMatchingTrace_insertZero_mem_deg_zero (a : Matching m) :
    (Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
        ((matchingDisk hT r).id a) ∈
      (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).deg 0 0 :=
  (Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).deg_le 0 0
    ((matchingDisk hT r).id_deg a)

/-- Matching foam identities inserted via `Trace.insertZeroHom` lie in bidegree `(0, 0)`. -/
theorem strictFoamTrace_insertZero_mem_deg_zero (a : Matching m) :
    (Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).f
        ((foamMatchingDisk (k := k) P r).id a) ∈
      (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).deg 0 0 :=
  (Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).deg_le 0 0
    ((foamMatchingDisk (k := k) P r).id_deg a)

/-- Bidegree `(0, 0)` chains of `Trace.complex (Bimodule.diagonal (matchingDisk hT r))` are
precisely the span of the length-zero matching identity insertions (paper X, lines 3980–3984). -/
theorem strictMatchingTrace_deg_zero_eq_span_insertZero :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).deg 0 0 =
      Submodule.span k (Set.range fun a : Matching m =>
        (Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
          ((matchingDisk hT r).id a)) := by
  apply le_antisymm
  · intro x hx
    have hfx : (strictMatchingTraceComparison hT r).f x ∈ (normalizedComplex hT r).deg 0 0 :=
      (strictMatchingTraceComparison hT r).deg_le 0 0 hx
    let c : Matching m →₀ k := (normalizedIdentitySectorEquiv hT r).symm ⟨_, hfx⟩
    have hc : (strictMatchingTraceComparison hT r).f x =
        (normalizedIdentitySectorEquiv hT r c).val :=
      congrArg Subtype.val ((normalizedIdentitySectorEquiv hT r).apply_symm_apply ⟨_, hfx⟩).symm
    have hsum : (normalizedIdentitySectorEquiv hT r c).val =
        ∑ a ∈ c.support, c a •
          (normalizedInsert hT r).f
            (Hochschild.tensor (matchingDisk hT r) (identityWord (matchingDisk hT r) a)) := by
      have hdecomp : c = ∑ a ∈ c.support, Finsupp.single a (c a) := (Finsupp.sum_single c).symm
      conv_lhs => rw [hdecomp]
      rw [map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (Unreduced.normalizationEquiv (matchingDisk hT r)).symm
          ((identitySectorEquiv hT r (Finsupp.single a (c a))).val) = _
      rw [identitySectorEquiv_single, map_smul]
      rfl
    have hx_eq : x = ∑ a ∈ c.support, c a •
        (Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
          ((matchingDisk hT r).id a) := by
      have hinv := LinearMap.congr_fun
        (congrArg GComplex.Hom.f (strictMatchingTraceComparisonInv_comp hT r)) x
      change (strictMatchingTraceComparisonInv hT r).f
          ((strictMatchingTraceComparison hT r).f x) = x at hinv
      rw [← hinv, hc, hsum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, ← strictMatchingTraceComparison_insertZero hT r a]
      congr 1
      let y : (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).V :=
        (Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
          ((matchingDisk hT r).id a)
      exact LinearMap.congr_fun
        (congrArg GComplex.Hom.f (strictMatchingTraceComparisonInv_comp hT r)) y
    rw [hx_eq]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ (c a) (Submodule.subset_span ⟨a, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact strictMatchingTrace_insertZero_mem_deg_zero hT r a

include hT in
/-- Bidegree `(0, 0)` chains of `Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` are
precisely the span of the length-zero matching foam identity insertions
(paper X, lines 3980–3984). -/
theorem strictFoamTrace_deg_zero_eq_span_insertZero :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).deg 0 0 =
      Submodule.span k (Set.range fun a : Matching m =>
        (Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).f
          ((foamMatchingDisk (k := k) P r).id a)) := by
  apply le_antisymm
  · intro x hx
    have hfx : (strictFoamToArcTrace hT r).f x ∈
        (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).deg 0 0 :=
      (strictFoamToArcTrace hT r).deg_le 0 0 hx
    rw [strictMatchingTrace_deg_zero_eq_span_insertZero hT r] at hfx
    have hinv : (strictArcToFoamTrace hT r).f ((strictFoamToArcTrace hT r).f x) = x :=
      LinearMap.congr_fun (congrArg GComplex.Hom.f (strictArcToFoamTrace_comp hT r)) x
    rw [← hinv]
    refine Submodule.span_induction (fun y hy => ?_) (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
      (fun c u _ hu => by rw [map_smul]; exact Submodule.smul_mem _ c hu) hfx
    rcases hy with ⟨a, rfl⟩
    have hid : (strictArcToFoamTrace hT r).f
        ((Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
          ((matchingDisk hT r).id a)) =
        (Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).f
          ((foamMatchingDisk (k := k) P r).id a) := by
      change (strictArcToFoamTrace hT r).f
          (Trace.insertZero (Bimodule.diagonal (matchingDisk hT r)) a
            ((matchingDisk hT r).id a)) = _
      rw [strictArcToFoamTrace, Trace.pushHom_insertZero]
      change Trace.insertZero (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a
          (((fromArcDGOn P hT (Matching.toArc P k r)).map a a).f ((matchingDisk hT r).id a)) = _
      have hmid : ((fromArcDGOn P hT (Matching.toArc P k r)).map a a).f
          ((matchingDisk hT r).id a) = (foamMatchingDisk (k := k) P r).id a :=
        (fromArcDGOn P hT (Matching.toArc P k r)).map_id a
      exact congrArg (Trace.insertZero (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a) hmid
    rw [hid]
    exact Submodule.subset_span ⟨a, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact strictFoamTrace_insertZero_mem_deg_zero (k := k) (P := P) r a

end MatchingComparisons

/-! ### Section 3: Proposition 7.2(1) bounds and ranks (`Field k`, `Transcendental k P.teeVal`) -/

section MatchingFieldResults

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

/-- The `AnnularCutModel` of `Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
def strictMatchingTraceCutModel :
    AnnularCutModel (Trace.complex (Bimodule.diagonal (matchingDisk hT r))) where
  C := normalizedComplex hT r
  quasiIso := quasiIsomorphic_of_quasiIso (strictMatchingTraceComparison_quasiIso hT r)
  deg_h _ _ := normalizedComplex_degree_h hT r
  deg_delta _ _ := normalizedComplex_degree_delta hT r

/-- Brundan–Stroppel bound on `Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))`,
given `Field k` and `hT : Transcendental k P.teeVal` (paper X, lines 3980–4012). -/
theorem strictMatchingTrace_brundanStroppelBound :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).BrundanStroppelBound :=
  GComplex.BrundanStroppelBound.of_injective (f := strictMatchingTraceComparison hT r)
    (Function.LeftInverse.injective (g := (strictMatchingTraceComparisonInv hT r).f) fun x =>
      LinearMap.congr_fun (congrArg GComplex.Hom.f (strictMatchingTraceComparisonInv_comp hT r)) x)
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r)

/-- Cohomology of `Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))` is supported in
`h ≤ 0` (paper X, Proposition 7.2(1), lines 3980–3984). -/
theorem strictMatchingTrace_cohHLE :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).CohHLE 0 :=
  (strictMatchingTraceCutModel hT r).cohHLE

/-- Cohomology of `Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))` is supported in
`δ = h + q ≥ 0` (paper X, Proposition 7.2(1), lines 3980–3984). -/
theorem strictMatchingTrace_cohGE :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).CohGE 0 :=
  (strictMatchingTraceCutModel hT r).cohGE

/-- **Concentration on `δ = 0`** for `Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))`,
given `Field k` and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem strictMatchingTrace_Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).Hdeg h q = ⊥ :=
  (strictMatchingTraceCutModel hT r).Hdeg_eq_bot
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

/-- **Catalan rank** in bidegree `(0, 0)` for
`Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))`, given `Field k` and
`hT : Transcendental k P.teeVal` (paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem strictMatchingTrace_finrank_Hdeg_zero :
    Module.finrank k ((Trace.complex (Bimodule.diagonal (matchingDisk hT r))).Hdeg 0 0) =
      catalan m :=
  (strictMatchingTraceCutModel hT r).finrank_Hdeg_zero.trans
    (finrank_normalized_degree_zero hT r)

/-- Every matching identity inserted at bar length zero is closed in
`Trace.complex (Bimodule.diagonal (matchingDisk hT r))`. -/
theorem strictMatchingTrace_insertZero_closed (a : Matching m) :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).d
        ((Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
          ((matchingDisk hT r).id a)) = 0 := by
  have hmem := (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).d_deg 0 0 _
    (strictMatchingTrace_insertZero_mem_deg_zero hT r a)
  rw [strictMatchingTrace_deg_h hT r (by omega), Submodule.mem_bot] at hmem
  exact hmem

/-- The cohomology classes of length-zero matching identity insertions span `Hdeg 0 0` of
`Strict.Trace.complex (Bimodule.diagonal (matchingDisk hT r))` (paper X, lines 3980–3984). -/
theorem strictMatchingTrace_Hdeg_zero_eq_span_insertZero :
    (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).Hdeg 0 0 =
      Submodule.span k (Set.range fun a : Matching m =>
        (Trace.complex (Bimodule.diagonal (matchingDisk hT r))).cls
          ((Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
            ((matchingDisk hT r).id a))
          (strictMatchingTrace_insertZero_closed hT r a)) := by
  let A := Trace.complex (Bimodule.diagonal (matchingDisk hT r))
  apply le_antisymm
  · intro ξ hξ
    obtain ⟨x, hx_closed, hx_deg, rfl⟩ := GComplex.mem_Hdeg.1 hξ
    rw [strictMatchingTrace_deg_zero_eq_span_insertZero hT r] at hx_deg
    have hclosed_deg : ∀ y ∈ A.deg 0 0, A.d y = 0 := fun y hy => by
      have hd := A.d_deg 0 0 y hy
      rw [strictMatchingTrace_deg_h hT r (by omega), Submodule.mem_bot] at hd
      exact hd
    have hcls : ∀ y (hy : y ∈ Submodule.span k (Set.range fun a : Matching m =>
        (Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
          ((matchingDisk hT r).id a))),
        ∀ (hyd : A.d y = 0),
          A.cls y hyd ∈ Submodule.span k (Set.range fun a : Matching m =>
            A.cls ((Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r)) a).f
              ((matchingDisk hT r).id a)) (strictMatchingTrace_insertZero_closed hT r a)) := by
      intro y hy
      refine Submodule.span_induction (fun z hz hzd => ?_) (fun h0 => ?_)
        (fun u v hu hv ihu ihv huvd => ?_) (fun c u hu ihu hcud => ?_) hy
      · rcases hz with ⟨a, rfl⟩
        exact Submodule.subset_span ⟨a, rfl⟩
      · have hzero : A.cls 0 h0 = 0 := by
          exact (GComplex.cls_eq_zero_iff h0).2 ⟨0, map_zero A.d⟩
        rw [hzero]
        exact zero_mem _
      · have hud : A.d u = 0 :=
          hclosed_deg u ((strictMatchingTrace_deg_zero_eq_span_insertZero hT r).symm ▸ hu)
        have hvd : A.d v = 0 :=
          hclosed_deg v ((strictMatchingTrace_deg_zero_eq_span_insertZero hT r).symm ▸ hv)
        have hadd : A.cls (u + v) huvd = A.cls u hud + A.cls v hvd := rfl
        rw [hadd]
        exact add_mem (ihu hud) (ihv hvd)
      · have hud : A.d u = 0 :=
          hclosed_deg u ((strictMatchingTrace_deg_zero_eq_span_insertZero hT r).symm ▸ hu)
        have hsmul : A.cls (c • u) hcud = c • A.cls u hud := rfl
        rw [hsmul]
        exact Submodule.smul_mem _ c (ihu hud)
    exact hcls x hx_deg hx_closed
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact GComplex.mem_Hdeg.2 ⟨_, strictMatchingTrace_insertZero_closed hT r a,
      strictMatchingTrace_insertZero_mem_deg_zero hT r a, rfl⟩

/-- The `AnnularCutModel` of `Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
def strictFoamTraceCutModel :
    AnnularCutModel (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))) where
  C := normalizedComplex hT r
  quasiIso := quasiIsomorphic_of_quasiIso (strictFoamTraceComparison_quasiIso hT r)
  deg_h _ _ := normalizedComplex_degree_h hT r
  deg_delta _ _ := normalizedComplex_degree_delta hT r

include hT in
/-- Brundan–Stroppel bound on `Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))`,
given `Field k` and `hT : Transcendental k P.teeVal` (paper X, lines 3980–4012). -/
theorem strictFoamTrace_brundanStroppelBound :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).BrundanStroppelBound :=
  GComplex.BrundanStroppelBound.of_injective (f := strictFoamTraceComparison hT r)
    (Function.LeftInverse.injective (g := (strictFoamTraceComparisonInv hT r).f) fun x =>
      LinearMap.congr_fun (congrArg GComplex.Hom.f (strictFoamTraceComparisonInv_comp hT r)) x)
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r)

include hT in
/-- Cohomology of `Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` is supported
in `h ≤ 0` (paper X, Proposition 7.2(1), lines 3980–3984). -/
theorem strictFoamTrace_cohHLE :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).CohHLE 0 :=
  (strictFoamTraceCutModel hT r).cohHLE

include hT in
/-- Cohomology of `Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` is supported
in `δ = h + q ≥ 0` (paper X, Proposition 7.2(1), lines 3980–3984). -/
theorem strictFoamTrace_cohGE :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).CohGE 0 :=
  (strictFoamTraceCutModel hT r).cohGE

include hT in
/-- **Concentration on `δ = 0`** for
`Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))`, given `Field k` and
`hT : Transcendental k P.teeVal` (paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem strictFoamTrace_Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).Hdeg h q = ⊥ :=
  (strictFoamTraceCutModel hT r).Hdeg_eq_bot
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

include hT in
/-- **Catalan rank** in bidegree `(0, 0)` for
`Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))`, given `Field k` and
`hT : Transcendental k P.teeVal` (paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem strictFoamTrace_finrank_Hdeg_zero :
    Module.finrank k
        ((Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).Hdeg 0 0) =
      catalan m :=
  (strictFoamTraceCutModel hT r).finrank_Hdeg_zero.trans
    (finrank_normalized_degree_zero hT r)

include hT in
/-- Every matching foam identity inserted at bar length zero is closed in
`Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))`. -/
theorem strictFoamTrace_insertZero_closed (a : Matching m) :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).d
        ((Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).f
          ((foamMatchingDisk (k := k) P r).id a)) = 0 := by
  have hmem := (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).d_deg 0 0 _
    (strictFoamTrace_insertZero_mem_deg_zero (k := k) (P := P) r a)
  rw [strictFoamTrace_deg_h hT r (by omega), Submodule.mem_bot] at hmem
  exact hmem

include hT in
/-- The cohomology classes of length-zero matching foam identity insertions span `Hdeg 0 0` of
`Strict.Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` (paper X, lines 3980–3984). -/
theorem strictFoamTrace_Hdeg_zero_eq_span_insertZero :
    (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).Hdeg 0 0 =
      Submodule.span k (Set.range fun a : Matching m =>
        (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))).cls
          ((Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).f
            ((foamMatchingDisk (k := k) P r).id a))
          (strictFoamTrace_insertZero_closed hT r a)) := by
  let A := Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))
  apply le_antisymm
  · intro ξ hξ
    obtain ⟨x, hx_closed, hx_deg, rfl⟩ := GComplex.mem_Hdeg.1 hξ
    rw [strictFoamTrace_deg_zero_eq_span_insertZero hT r] at hx_deg
    have hclosed_deg : ∀ y ∈ A.deg 0 0, A.d y = 0 := fun y hy => by
      have hd := A.d_deg 0 0 y hy
      rw [strictFoamTrace_deg_h hT r (by omega), Submodule.mem_bot] at hd
      exact hd
    have hcls : ∀ y (hy : y ∈ Submodule.span k (Set.range fun a : Matching m =>
        (Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).f
          ((foamMatchingDisk (k := k) P r).id a))),
        ∀ (hyd : A.d y = 0),
          A.cls y hyd ∈ Submodule.span k (Set.range fun a : Matching m =>
            A.cls ((Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r)) a).f
              ((foamMatchingDisk (k := k) P r).id a))
              (strictFoamTrace_insertZero_closed hT r a)) := by
      intro y hy
      refine Submodule.span_induction (fun z hz hzd => ?_) (fun h0 => ?_)
        (fun u v hu hv ihu ihv huvd => ?_) (fun c u hu ihu hcud => ?_) hy
      · rcases hz with ⟨a, rfl⟩
        exact Submodule.subset_span ⟨a, rfl⟩
      · have hzero : A.cls 0 h0 = 0 := (GComplex.cls_eq_zero_iff h0).2 ⟨0, map_zero A.d⟩
        rw [hzero]
        exact zero_mem _
      · have hud : A.d u = 0 :=
          hclosed_deg u ((strictFoamTrace_deg_zero_eq_span_insertZero hT r).symm ▸ hu)
        have hvd : A.d v = 0 :=
          hclosed_deg v ((strictFoamTrace_deg_zero_eq_span_insertZero hT r).symm ▸ hv)
        have hadd : A.cls (u + v) huvd = A.cls u hud + A.cls v hvd := rfl
        rw [hadd]
        exact add_mem (ihu hud) (ihv hvd)
      · have hud : A.d u = 0 :=
          hclosed_deg u ((strictFoamTrace_deg_zero_eq_span_insertZero hT r).symm ▸ hu)
        have hsmul : A.cls (c • u) hcud = c • A.cls u hud := rfl
        rw [hsmul]
        exact Submodule.smul_mem _ c (ihu hud)
    exact hcls x hx_deg hx_closed
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact GComplex.mem_Hdeg.2 ⟨_, strictFoamTrace_insertZero_closed hT r a,
      strictFoamTrace_insertZero_mem_deg_zero (k := k) (P := P) r a, rfl⟩

end MatchingFieldResults

/-! ### Section 4: Binary and multi-track external product transport -/

section ExternalProductRing

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

private theorem tensorMap_comp_inverse {A A' B B' : GComplex k}
    (φ : GComplex.Hom A A') (φ' : GComplex.Hom A' A)
    (ψ : GComplex.Hom B B') (ψ' : GComplex.Hom B' B)
    (hφ : φ.comp φ' = GComplex.Hom.id A') (hψ : ψ.comp ψ' = GComplex.Hom.id B') :
    (φ.tensorMap ψ).comp (φ'.tensorMap ψ') = GComplex.Hom.id (A'.tensor B') := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
  change φ.f (φ'.f x) ⊗ₜ[k] ψ.f (ψ'.f y) = x ⊗ₜ[k] y
  rw [show φ.f (φ'.f x) = x from LinearMap.congr_fun (congrArg GComplex.Hom.f hφ) x,
    show ψ.f (ψ'.f y) = y from LinearMap.congr_fun (congrArg GComplex.Hom.f hψ) y]

/-- Bigraded Eilenberg–Zilber deformation retract comparing the strict diagonal trace of the
external product of two matching foam disk categories with the tensor product of their
normalized matching complexes (paper X, lines 4115–4130). -/
def strictFoamTracePairDeformationRetract {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    GComplex.DeformationRetract
      (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
        (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂))))
      ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)) :=
  (Trace.ezDeformationRetract
      (Bimodule.diagonal (foamMatchingDisk (k := k) P r₁))
      (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂))).trans
    (deformationRetractOfInverse
      ((strictFoamTraceComparison hT r₁).tensorMap (strictFoamTraceComparison hT r₂))
      ((strictFoamTraceComparisonInv hT r₁).tensorMap (strictFoamTraceComparisonInv hT r₂))
      (tensorMap_comp_inverse _ _ _ _
        (strictFoamTraceComparison_comp_inv hT r₁) (strictFoamTraceComparison_comp_inv hT r₂))
      (tensorMap_comp_inverse _ _ _ _
        (strictFoamTraceComparisonInv_comp hT r₁) (strictFoamTraceComparisonInv_comp hT r₂)))

/-- Binary Alexander–Whitney comparison chain map for the external product of two matching foam
diagonal bimodules (paper X, lines 4115–4130). -/
def strictFoamTracePairComparison {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    GComplex.Hom
      (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
        (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂))))
      ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)) :=
  (strictFoamTracePairDeformationRetract hT r₁ r₂).project

/-- `strictFoamTracePairComparison` is a quasi-isomorphism over any commutative ring `k`. -/
theorem strictFoamTracePairComparison_quasiIso {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    (strictFoamTracePairComparison hT r₁ r₂).QuasiIso :=
  (strictFoamTracePairDeformationRetract hT r₁ r₂).project_quasiIso

/-- Length-zero external product insertion of two matching foam identities maps to the tensor
product of the two named matching identity classes in
`normalizedComplex hT r₁ ⊗ normalizedComplex hT r₂` (paper X, lines 1757–1762, 4115–4130). -/
theorem strictFoamTracePairComparison_insertZero {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂)
    (a₁ : Matching m₁) (a₂ : Matching m₂) :
    (strictFoamTracePairComparison hT r₁ r₂).f
        ((Trace.insertZeroHom
            ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
              (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂))) (a₁, a₂)).f
          ((foamMatchingDisk (k := k) P r₁).id a₁ ⊗ₜ[k]
            (foamMatchingDisk (k := k) P r₂).id a₂)) =
      ((normalizedInsert hT r₁).f
          (Hochschild.tensor (matchingDisk hT r₁) (identityWord (matchingDisk hT r₁) a₁))) ⊗ₜ[k]
        ((normalizedInsert hT r₂).f
          (Hochschild.tensor (matchingDisk hT r₂) (identityWord (matchingDisk hT r₂) a₂))) := by
  change ((strictFoamTraceComparison hT r₁).tensorMap (strictFoamTraceComparison hT r₂)).f
      ((Trace.alexanderWhitney
          (Bimodule.diagonal (foamMatchingDisk (k := k) P r₁))
          (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂))).f
        (Trace.insertZero
          ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
            (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂))) (a₁, a₂)
          ((foamMatchingDisk (k := k) P r₁).id a₁ ⊗ₜ[k]
            (foamMatchingDisk (k := k) P r₂).id a₂))) = _
  rw [Trace.alexanderWhitney_insertZero]
  change (strictFoamTraceComparison hT r₁).f
        ((Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)) a₁).f
          ((foamMatchingDisk (k := k) P r₁).id a₁)) ⊗ₜ[k]
      (strictFoamTraceComparison hT r₂).f
        ((Trace.insertZeroHom (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)) a₂).f
          ((foamMatchingDisk (k := k) P r₂).id a₂)) = _
  exact congrArg₂ (· ⊗ₜ[k] ·) (strictFoamTraceComparison_insertZero hT r₁ a₁)
    (strictFoamTraceComparison_insertZero hT r₂ a₂)

/-- Bigraded Eilenberg–Zilber deformation retract comparing the strict diagonal trace of the
external product of two matching disk categories with the tensor product of their normalized
matching complexes (paper X, lines 4115–4130). -/
def strictMatchingTracePairDeformationRetract {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    GComplex.DeformationRetract
      (Trace.complex ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
        (Bimodule.diagonal (matchingDisk hT r₂))))
      ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)) :=
  (Trace.ezDeformationRetract
      (Bimodule.diagonal (matchingDisk hT r₁))
      (Bimodule.diagonal (matchingDisk hT r₂))).trans
    (deformationRetractOfInverse
      ((strictMatchingTraceComparison hT r₁).tensorMap (strictMatchingTraceComparison hT r₂))
      ((strictMatchingTraceComparisonInv hT r₁).tensorMap (strictMatchingTraceComparisonInv hT r₂))
      (tensorMap_comp_inverse _ _ _ _
        (strictMatchingTraceComparison_comp_inv hT r₁)
        (strictMatchingTraceComparison_comp_inv hT r₂))
      (tensorMap_comp_inverse _ _ _ _
        (strictMatchingTraceComparisonInv_comp hT r₁)
        (strictMatchingTraceComparisonInv_comp hT r₂)))

/-- Binary Alexander–Whitney comparison chain map for the external product of two matching disk
diagonal bimodules (paper X, lines 4115–4130). -/
def strictMatchingTracePairComparison {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    GComplex.Hom
      (Trace.complex ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
        (Bimodule.diagonal (matchingDisk hT r₂))))
      ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)) :=
  (strictMatchingTracePairDeformationRetract hT r₁ r₂).project

/-- `strictMatchingTracePairComparison` is a quasi-isomorphism over any commutative ring `k`. -/
theorem strictMatchingTracePairComparison_quasiIso {m₁ m₂ : ℕ}
    (r₁ : Matching m₁) (r₂ : Matching m₂) :
    (strictMatchingTracePairComparison hT r₁ r₂).QuasiIso :=
  (strictMatchingTracePairDeformationRetract hT r₁ r₂).project_quasiIso

/-- Length-zero external product insertion of two matching disk identities maps to the tensor
product of the two named matching identity classes in
`normalizedComplex hT r₁ ⊗ normalizedComplex hT r₂`. -/
theorem strictMatchingTracePairComparison_insertZero {m₁ m₂ : ℕ}
    (r₁ : Matching m₁) (r₂ : Matching m₂) (a₁ : Matching m₁) (a₂ : Matching m₂) :
    (strictMatchingTracePairComparison hT r₁ r₂).f
        ((Trace.insertZeroHom
            ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
              (Bimodule.diagonal (matchingDisk hT r₂))) (a₁, a₂)).f
          ((matchingDisk hT r₁).id a₁ ⊗ₜ[k] (matchingDisk hT r₂).id a₂)) =
      ((normalizedInsert hT r₁).f
          (Hochschild.tensor (matchingDisk hT r₁) (identityWord (matchingDisk hT r₁) a₁))) ⊗ₜ[k]
        ((normalizedInsert hT r₂).f
          (Hochschild.tensor (matchingDisk hT r₂) (identityWord (matchingDisk hT r₂) a₂))) := by
  change ((strictMatchingTraceComparison hT r₁).tensorMap (strictMatchingTraceComparison hT r₂)).f
      ((Trace.alexanderWhitney
          (Bimodule.diagonal (matchingDisk hT r₁))
          (Bimodule.diagonal (matchingDisk hT r₂))).f
        (Trace.insertZero
          ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
            (Bimodule.diagonal (matchingDisk hT r₂))) (a₁, a₂)
          ((matchingDisk hT r₁).id a₁ ⊗ₜ[k] (matchingDisk hT r₂).id a₂))) = _
  rw [Trace.alexanderWhitney_insertZero]
  change (strictMatchingTraceComparison hT r₁).f
        ((Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r₁)) a₁).f
          ((matchingDisk hT r₁).id a₁)) ⊗ₜ[k]
      (strictMatchingTraceComparison hT r₂).f
        ((Trace.insertZeroHom (Bimodule.diagonal (matchingDisk hT r₂)) a₂).f
          ((matchingDisk hT r₂).id a₂)) = _
  exact congrArg₂ (· ⊗ₜ[k] ·) (strictMatchingTraceComparison_insertZero hT r₁ a₁)
    (strictMatchingTraceComparison_insertZero hT r₂ a₂)

/-- The list of strict diagonal foam matching trace complexes associated with a list of matching
tracks (paper X, lines 4115–4130). -/
def strictFoamTraceTrackList (P : Pigments R) (tracks : List (Σ m : ℕ, Matching m)) :
    List (GComplex k) :=
  tracks.map fun t => Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P t.2))

/-- Pairwise deformation retract list comparing each strict foam trace track to its normalized
matching complex. -/
def strictFoamTraceRetractList :
    (tracks : List (Σ m : ℕ, Matching m)) →
      GComplex.DeformationRetract.RetractList
        (strictFoamTraceTrackList (k := k) P tracks)
        (tracks.map fun t => normalizedComplex hT t.2)
  | [] => .nil
  | t :: ts =>
      .cons
        (deformationRetractOfInverse
          (strictFoamTraceComparison hT t.2)
          (strictFoamTraceComparisonInv hT t.2)
          (strictFoamTraceComparison_comp_inv hT t.2)
          (strictFoamTraceComparisonInv_comp hT t.2))
        (strictFoamTraceRetractList ts)

/-- Iterated deformation retract comparing the multi-track tensor product of strict diagonal foam
traces with the multi-track tensor product of normalized matching complexes (paper X,
lines 4115–4130). -/
def strictFoamTraceTrackTensorRetract (tracks : List (Σ m : ℕ, Matching m)) :
    GComplex.DeformationRetract
      ((strictFoamTraceTrackList (k := k) P tracks).foldr GComplex.tensor (GComplex.unit k))
      ((tracks.map fun t => normalizedComplex hT t.2).foldr GComplex.tensor (GComplex.unit k)) :=
  GComplex.DeformationRetract.tensorList (strictFoamTraceRetractList hT tracks)

/-- Multi-track chain comparison from the ordered tensor product of strict foam diagonal traces
to the ordered tensor product of normalized matching complexes. -/
def strictFoamTraceTrackTensorComparison (tracks : List (Σ m : ℕ, Matching m)) :
    GComplex.Hom
      ((strictFoamTraceTrackList (k := k) P tracks).foldr GComplex.tensor (GComplex.unit k))
      ((tracks.map fun t => normalizedComplex hT t.2).foldr GComplex.tensor (GComplex.unit k)) :=
  (strictFoamTraceTrackTensorRetract hT tracks).project

/-- `strictFoamTraceTrackTensorComparison` is a quasi-isomorphism over any commutative ring `k`. -/
theorem strictFoamTraceTrackTensorComparison_quasiIso (tracks : List (Σ m : ℕ, Matching m)) :
    (strictFoamTraceTrackTensorComparison hT tracks).QuasiIso :=
  (strictFoamTraceTrackTensorRetract hT tracks).project_quasiIso

end ExternalProductRing

section ExternalProductField

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

private theorem normalizedPair_deg_h {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    ∀ h q : ℤ, 0 < h → ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)).deg h q = ⊥ :=
  GComplex.tensor_deg_h
    (fun _ _ hh => normalizedComplex_degree_h hT r₁ hh)
    (fun _ _ hh => normalizedComplex_degree_h hT r₂ hh)

private theorem normalizedPair_deg_delta {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    ∀ h q : ℤ, h + q < 0 →
      ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)).deg h q = ⊥ :=
  GComplex.tensor_deg_delta
    (fun _ _ hq => normalizedComplex_degree_delta hT r₁ hq)
    (fun _ _ hq => normalizedComplex_degree_delta hT r₂ hq)

private theorem normalizedPair_brundanStroppelBound {m₁ m₂ : ℕ}
    (r₁ : Matching m₁) (r₂ : Matching m₂) :
    ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)).BrundanStroppelBound :=
  GComplex.BrundanStroppelBound.tensor
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r₁)
    (BrundanStroppel.normalizedComplex_brundanStroppelBound hT r₂)
    (fun _ _ hq => normalizedComplex_degree_delta hT r₁ hq)
    (fun _ _ hq => normalizedComplex_degree_delta hT r₂ hq)

private theorem normalizedPair_finrank_deg_zero {m₁ m₂ : ℕ}
    (r₁ : Matching m₁) (r₂ : Matching m₂) :
    Module.finrank k (((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)).deg 0 0) =
      catalan m₁ * catalan m₂ := by
  rw [GComplex.finrank_tensor_deg_zero
      (fun _ _ hh => normalizedComplex_degree_h hT r₁ hh)
      (fun _ _ hq => normalizedComplex_degree_delta hT r₁ hq)
      (fun _ _ hh => normalizedComplex_degree_h hT r₂ hh)
      (fun _ _ hq => normalizedComplex_degree_delta hT r₂ hq),
    finrank_normalized_degree_zero hT r₁, finrank_normalized_degree_zero hT r₂]

/-- The `AnnularCutModel` of the binary external product of two matching foam diagonal bimodules
(paper X, Proposition 7.2(1), lines 4115–4130). -/
def strictFoamTracePairCutModel {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    AnnularCutModel
      (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
        (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)))) where
  C := (normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)
  quasiIso := quasiIsomorphic_of_quasiIso (strictFoamTracePairComparison_quasiIso hT r₁ r₂)
  deg_h := normalizedPair_deg_h hT r₁ r₂
  deg_delta := normalizedPair_deg_delta hT r₁ r₂

include hT in
/-- Cohomology of the strict diagonal trace of the external product of two matching foam disk
categories is supported in `h ≤ 0` (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictFoamTracePair_cohHLE {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
      (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)))).CohHLE 0 :=
  (strictFoamTracePairCutModel hT r₁ r₂).cohHLE

include hT in
/-- Cohomology of the strict diagonal trace of the external product of two matching foam disk
categories is supported in `δ = h + q ≥ 0` (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictFoamTracePair_cohGE {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
      (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)))).CohGE 0 :=
  (strictFoamTracePairCutModel hT r₁ r₂).cohGE

include hT in
/-- **Concentration on `δ = 0`** for the strict diagonal trace of the external product of two
matching foam disk categories, given `Field k` and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictFoamTracePair_Hdeg_eq_bot {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
      (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)))).Hdeg h q = ⊥ :=
  (strictFoamTracePairCutModel hT r₁ r₂).Hdeg_eq_bot
    (normalizedPair_brundanStroppelBound hT r₁ r₂) hq hh

include hT in
/-- **Catalan-product rank** in bidegree `(0, 0)` for the strict diagonal trace of the external
product of two matching foam disk categories, given `Field k` and `hT : Transcendental k P.teeVal`
(paper X, lines 4115–4130). -/
theorem strictFoamTracePair_finrank_Hdeg_zero {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    Module.finrank k
        ((Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
          (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)))).Hdeg 0 0) =
      catalan m₁ * catalan m₂ :=
  (strictFoamTracePairCutModel hT r₁ r₂).finrank_Hdeg_zero.trans
    (normalizedPair_finrank_deg_zero hT r₁ r₂)

omit hT in
/-- Every length-zero external product of two matching foam identities is closed in the binary
external-product trace complex. -/
theorem strictFoamTracePair_insertZero_closed {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂)
    (a₁ : Matching m₁) (a₂ : Matching m₂) :
    (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
        (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)))).d
      ((Trace.insertZeroHom
          ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
            (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂))) (a₁, a₂)).f
        ((foamMatchingDisk (k := k) P r₁).id a₁ ⊗ₜ[k]
          (foamMatchingDisk (k := k) P r₂).id a₂)) = 0 := by
  let P₁ := Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)
  let P₂ := Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)
  rw [← (Trace.insertZeroHom (P₁.boxtimes P₂) (a₁, a₂)).comm_apply]
  change (Trace.insertZeroHom (P₁.boxtimes P₂) (a₁, a₂)).f
    ((((foamMatchingDisk (k := k) P r₁).Hom a₁ a₁).tensor
      ((foamMatchingDisk (k := k) P r₂).Hom a₂ a₂)).d
      ((foamMatchingDisk (k := k) P r₁).id a₁ ⊗ₜ[k]
        (foamMatchingDisk (k := k) P r₂).id a₂)) = 0
  have hd : (((foamMatchingDisk (k := k) P r₁).Hom a₁ a₁).tensor
        ((foamMatchingDisk (k := k) P r₂).Hom a₂ a₂)).d
      ((foamMatchingDisk (k := k) P r₁).id a₁ ⊗ₜ[k]
        (foamMatchingDisk (k := k) P r₂).id a₂) = 0 := by
    change ((foamMatchingDisk (k := k) P r₁).Hom a₁ a₁).d
        ((foamMatchingDisk (k := k) P r₁).id a₁) ⊗ₜ[k]
          (foamMatchingDisk (k := k) P r₂).id a₂ +
      ((foamMatchingDisk (k := k) P r₁).Hom a₁ a₁).sgn
        ((foamMatchingDisk (k := k) P r₁).id a₁) ⊗ₜ[k]
          ((foamMatchingDisk (k := k) P r₂).Hom a₂ a₂).d
            ((foamMatchingDisk (k := k) P r₂).id a₂) = 0
    rw [(foamMatchingDisk (k := k) P r₁).id_closed a₁,
      (foamMatchingDisk (k := k) P r₂).id_closed a₂,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  rw [hd, map_zero]

include hT in
/-- The length-zero external products of matching foam identities span `Hdeg 0 0` of
`Trace.complex ((Bimodule.diagonal (foamMatchingDisk P r₁)).boxtimes (Bimodule.diagonal ...))`
(paper X, lines 4115–4130). -/
theorem strictFoamTracePair_Hdeg_zero_eq_span_insertZero {m₁ m₂ : ℕ}
    (r₁ : Matching m₁) (r₂ : Matching m₂) :
    (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
        (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)))).Hdeg 0 0 =
      Submodule.span k (Set.range fun p : Matching m₁ × Matching m₂ =>
        (Trace.complex ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
          (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)))).cls
          ((Trace.insertZeroHom
              ((Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)).boxtimes
                (Bimodule.diagonal (foamMatchingDisk (k := k) P r₂))) p).f
            ((foamMatchingDisk (k := k) P r₁).id p.1 ⊗ₜ[k]
              (foamMatchingDisk (k := k) P r₂).id p.2))
          (strictFoamTracePair_insertZero_closed (k := k) (P := P) r₁ r₂ p.1 p.2)) := by
  let P₁ := Bimodule.diagonal (foamMatchingDisk (k := k) P r₁)
  let P₂ := Bimodule.diagonal (foamMatchingDisk (k := k) P r₂)
  let A := Trace.complex (P₁.boxtimes P₂)
  let B := (normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)
  let φ : GComplex.Hom A B := strictFoamTracePairComparison hT r₁ r₂
  have hφ : φ.QuasiIso := strictFoamTracePairComparison_quasiIso hT r₁ r₂
  let spanSub : Submodule k A.H :=
    Submodule.span k (Set.range fun p : Matching m₁ × Matching m₂ =>
      A.cls ((Trace.insertZeroHom (P₁.boxtimes P₂) p).f
          ((foamMatchingDisk (k := k) P r₁).id p.1 ⊗ₜ[k]
            (foamMatchingDisk (k := k) P r₂).id p.2))
        (strictFoamTracePair_insertZero_closed (k := k) (P := P) r₁ r₂ p.1 p.2))
  have hle : spanSub ≤ A.Hdeg 0 0 := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a₁, a₂⟩, rfl⟩
    refine GComplex.mem_Hdeg.2
      ⟨_, strictFoamTracePair_insertZero_closed (k := k) (P := P) r₁ r₂ a₁ a₂, ?_, rfl⟩
    exact (Trace.insertZeroHom (P₁.boxtimes P₂) (a₁, a₂)).deg_le 0 0
      (GComplex.tmul_mem_tensorDeg _ _ ((foamMatchingDisk (k := k) P r₁).id_deg a₁)
        ((foamMatchingDisk (k := k) P r₂).id_deg a₂) (zero_add 0) (zero_add 0))
  apply le_antisymm _ hle
  intro ξ hξ
  have hφξ : φ.mapH ξ ∈ B.Hdeg 0 0 := φ.mapH_mem_Hdeg hξ
  obtain ⟨z, hz_closed, hz_deg, hz_eq⟩ := GComplex.mem_Hdeg.1 hφξ
  let e := GComplex.tensorDegZeroEquiv
    (fun _ _ hh => normalizedComplex_degree_h hT r₁ hh)
    (fun _ _ hq => normalizedComplex_degree_delta hT r₁ hq)
    (fun _ _ hh => normalizedComplex_degree_h hT r₂ hh)
    (fun _ _ hq => normalizedComplex_degree_delta hT r₂ hq)
  let w : ((normalizedComplex hT r₁).deg 0 0) ⊗[k] ((normalizedComplex hT r₂).deg 0 0) :=
    e.symm ⟨z, hz_deg⟩
  have hw_eq : z = (e w).val := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz_deg⟩).symm
  have hw_mem : ∀ u : ((normalizedComplex hT r₁).deg 0 0) ⊗[k] ((normalizedComplex hT r₂).deg 0 0),
      ∃ η ∈ spanSub, φ.mapH η = B.cls (e u).val (by
        have hd := B.d_deg 0 0 (e u).val (e u).property
        rw [normalizedPair_deg_h hT r₁ r₂ (0 + 1) 0 (by omega), Submodule.mem_bot] at hd
        exact hd) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x₁ x₂ =>
      let c₁ : Matching m₁ →₀ k := (normalizedIdentitySectorEquiv hT r₁).symm x₁
      let c₂ : Matching m₂ →₀ k := (normalizedIdentitySectorEquiv hT r₂).symm x₂
      have hx₁ : x₁.val = ∑ a₁ ∈ c₁.support, c₁ a₁ •
          (normalizedInsert hT r₁).f
            (Hochschild.tensor (matchingDisk hT r₁) (identityWord (matchingDisk hT r₁) a₁)) := by
        have h1 : x₁.val = (normalizedIdentitySectorEquiv hT r₁ c₁).val :=
          congrArg Subtype.val ((normalizedIdentitySectorEquiv hT r₁).apply_symm_apply x₁).symm
        have hdecomp : c₁ = ∑ a₁ ∈ c₁.support, Finsupp.single a₁ (c₁ a₁) :=
          (Finsupp.sum_single c₁).symm
        rw [h1]
        conv_lhs => rw [hdecomp]
        rw [map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        change (Unreduced.normalizationEquiv (matchingDisk hT r₁)).symm
            ((identitySectorEquiv hT r₁ (Finsupp.single a₁ (c₁ a₁))).val) = _
        rw [identitySectorEquiv_single, map_smul]
        rfl
      have hx₂ : x₂.val = ∑ a₂ ∈ c₂.support, c₂ a₂ •
          (normalizedInsert hT r₂).f
            (Hochschild.tensor (matchingDisk hT r₂) (identityWord (matchingDisk hT r₂) a₂)) := by
        have h2 : x₂.val = (normalizedIdentitySectorEquiv hT r₂ c₂).val :=
          congrArg Subtype.val ((normalizedIdentitySectorEquiv hT r₂).apply_symm_apply x₂).symm
        have hdecomp : c₂ = ∑ a₂ ∈ c₂.support, Finsupp.single a₂ (c₂ a₂) :=
          (Finsupp.sum_single c₂).symm
        rw [h2]
        conv_lhs => rw [hdecomp]
        rw [map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        change (Unreduced.normalizationEquiv (matchingDisk hT r₂)).symm
            ((identitySectorEquiv hT r₂ (Finsupp.single a₂ (c₂ a₂))).val) = _
        rw [identitySectorEquiv_single, map_smul]
        rfl
      let η : A.H := ∑ a₁ ∈ c₁.support, ∑ a₂ ∈ c₂.support, (c₁ a₁ * c₂ a₂) •
        A.cls ((Trace.insertZeroHom (P₁.boxtimes P₂) (a₁, a₂)).f
            ((foamMatchingDisk (k := k) P r₁).id a₁ ⊗ₜ[k]
              (foamMatchingDisk (k := k) P r₂).id a₂))
          (strictFoamTracePair_insertZero_closed (k := k) (P := P) r₁ r₂ a₁ a₂)
      refine ⟨η, Submodule.sum_mem _ fun a₁ _ => Submodule.sum_mem _ fun a₂ _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a₁, a₂), rfl⟩), ?_⟩
      have hmap : φ.mapH η = ∑ a₁ ∈ c₁.support, ∑ a₂ ∈ c₂.support, (c₁ a₁ * c₂ a₂) •
          B.cls (((normalizedInsert hT r₁).f
              (Hochschild.tensor (matchingDisk hT r₁) (identityWord (matchingDisk hT r₁) a₁))) ⊗ₜ[k]
            ((normalizedInsert hT r₂).f
              (Hochschild.tensor (matchingDisk hT r₂) (identityWord (matchingDisk hT r₂) a₂))))
            (by
              rw [← strictFoamTracePairComparison_insertZero hT r₁ r₂ a₁ a₂, ← φ.comm_apply,
                strictFoamTracePair_insertZero_closed (k := k) (P := P) r₁ r₂ a₁ a₂,
                map_zero]) := by
        simp only [η, map_sum, map_smul]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        congr 1
        rw [φ.mapH_cls]
        apply B.cls_eq_of_sub_eq_d _ _ 0
        rw [map_zero, strictFoamTracePairComparison_insertZero hT r₁ r₂ a₁ a₂, sub_self]
      rw [hmap]
      have hval : (e (x₁ ⊗ₜ[k] x₂)).val = x₁.val ⊗ₜ[k] x₂.val := rfl
      have hsum_tmul : x₁.val ⊗ₜ[k] x₂.val =
          ∑ a₁ ∈ c₁.support, ∑ a₂ ∈ c₂.support, (c₁ a₁ * c₂ a₂) •
            (((normalizedInsert hT r₁).f
                (Hochschild.tensor (matchingDisk hT r₁)
                  (identityWord (matchingDisk hT r₁) a₁))) ⊗ₜ[k]
              ((normalizedInsert hT r₂).f
                (Hochschild.tensor (matchingDisk hT r₂)
                  (identityWord (matchingDisk hT r₂) a₂)))) := by
        rw [hx₁, hx₂, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm,
          ← TensorProduct.smul_tmul']
      have hcocyc : ∀ a₁ a₂,
          B.d (((normalizedInsert hT r₁).f
              (Hochschild.tensor (matchingDisk hT r₁)
                (identityWord (matchingDisk hT r₁) a₁))) ⊗ₜ[k]
            ((normalizedInsert hT r₂).f
              (Hochschild.tensor (matchingDisk hT r₂)
                (identityWord (matchingDisk hT r₂) a₂)))) = 0 := fun a₁ a₂ => by
        rw [← strictFoamTracePairComparison_insertZero hT r₁ r₂ a₁ a₂, ← φ.comm_apply,
          strictFoamTracePair_insertZero_closed (k := k) (P := P) r₁ r₂ a₁ a₂, map_zero]
      have he_closed : B.d (e (x₁ ⊗ₜ[k] x₂)).val = 0 := by
        have hd := B.d_deg 0 0 (e (x₁ ⊗ₜ[k] x₂)).val (e (x₁ ⊗ₜ[k] x₂)).property
        rw [normalizedPair_deg_h hT r₁ r₂ (0 + 1) 0 (by omega), Submodule.mem_bot] at hd
        exact hd
      have hcls_sum : B.cls (e (x₁ ⊗ₜ[k] x₂)).val he_closed =
          ∑ a₁ ∈ c₁.support, ∑ a₂ ∈ c₂.support, (c₁ a₁ * c₂ a₂) •
            B.cls (((normalizedInsert hT r₁).f
                (Hochschild.tensor (matchingDisk hT r₁)
                  (identityWord (matchingDisk hT r₁) a₁))) ⊗ₜ[k]
              ((normalizedInsert hT r₂).f
                (Hochschild.tensor (matchingDisk hT r₂)
                  (identityWord (matchingDisk hT r₂) a₂)))) (hcocyc a₁ a₂) := by
        let f : Matching m₁ × Matching m₂ → B.cocycles := fun p =>
          ⟨_, hcocyc p.1 p.2⟩
        have heq_cocyc : (⟨(e (x₁ ⊗ₜ[k] x₂)).val, he_closed⟩ : B.cocycles) =
            ∑ a₁ ∈ c₁.support, ∑ a₂ ∈ c₂.support, (c₁ a₁ * c₂ a₂) • f (a₁, a₂) := by
          apply Subtype.ext
          rw [hval, hsum_tmul, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Submodule.coe_sum]
          rfl
        change (Submodule.mkQ _ : B.cocycles →ₗ[k] B.H) ⟨(e (x₁ ⊗ₜ[k] x₂)).val, he_closed⟩ = _
        rw [heq_cocyc, map_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [map_smul]
        rfl
      exact hcls_sum.symm
    | add u₁ u₂ ih₁ ih₂ =>
      obtain ⟨η₁, hη₁, heq₁⟩ := ih₁
      obtain ⟨η₂, hη₂, heq₂⟩ := ih₂
      refine ⟨η₁ + η₂, add_mem hη₁ hη₂, ?_⟩
      rw [map_add, heq₁, heq₂]
      apply B.cls_eq_of_sub_eq_d _ _ 0
      rw [map_zero, map_add, Submodule.coe_add, sub_self]
  obtain ⟨η, hη, hφ_eq⟩ := hw_mem w
  have hcls_eq : φ.mapH η = φ.mapH ξ := by
    rw [hφ_eq, ← hz_eq]
    apply B.cls_eq_of_sub_eq_d _ _ 0
    rw [map_zero, ← hw_eq, sub_self]
  rw [← hφ.1 hcls_eq]
  exact hη

/-- The `AnnularCutModel` of the binary external product of two matching disk diagonal bimodules
(paper X, Proposition 7.2(1), lines 4115–4130). -/
def strictMatchingTracePairCutModel {m₁ m₂ : ℕ}
    (r₁ : Matching m₁) (r₂ : Matching m₂) :
    AnnularCutModel
      (Trace.complex ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
        (Bimodule.diagonal (matchingDisk hT r₂)))) where
  C := (normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)
  quasiIso := quasiIsomorphic_of_quasiIso (strictMatchingTracePairComparison_quasiIso hT r₁ r₂)
  deg_h := normalizedPair_deg_h hT r₁ r₂
  deg_delta := normalizedPair_deg_delta hT r₁ r₂

/-- Cohomology of the strict diagonal trace of the external product of two matching disk categories
is supported in `h ≤ 0` (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictMatchingTracePair_cohHLE {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    (Trace.complex ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
      (Bimodule.diagonal (matchingDisk hT r₂)))).CohHLE 0 :=
  (strictMatchingTracePairCutModel hT r₁ r₂).cohHLE

/-- Cohomology of the strict diagonal trace of the external product of two matching disk categories
is supported in `δ = h + q ≥ 0` (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictMatchingTracePair_cohGE {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂) :
    (Trace.complex ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
      (Bimodule.diagonal (matchingDisk hT r₂)))).CohGE 0 :=
  (strictMatchingTracePairCutModel hT r₁ r₂).cohGE

/-- **Concentration on `δ = 0`** for the strict diagonal trace of the external product of two
matching disk categories, given `Field k` and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictMatchingTracePair_Hdeg_eq_bot {m₁ m₂ : ℕ} (r₁ : Matching m₁) (r₂ : Matching m₂)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (Trace.complex ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
      (Bimodule.diagonal (matchingDisk hT r₂)))).Hdeg h q = ⊥ :=
  (strictMatchingTracePairCutModel hT r₁ r₂).Hdeg_eq_bot
    (normalizedPair_brundanStroppelBound hT r₁ r₂) hq hh

/-- **Catalan-product rank** in bidegree `(0, 0)` for the strict diagonal trace of the external
product of two matching disk categories, given `Field k` and `hT : Transcendental k P.teeVal`
(paper X, lines 4115–4130). -/
theorem strictMatchingTracePair_finrank_Hdeg_zero {m₁ m₂ : ℕ}
    (r₁ : Matching m₁) (r₂ : Matching m₂) :
    Module.finrank k
        ((Trace.complex ((Bimodule.diagonal (matchingDisk hT r₁)).boxtimes
          (Bimodule.diagonal (matchingDisk hT r₂)))).Hdeg 0 0) =
      catalan m₁ * catalan m₂ :=
  (strictMatchingTracePairCutModel hT r₁ r₂).finrank_Hdeg_zero.trans
    (normalizedPair_finrank_deg_zero hT r₁ r₂)

/-! ### Multi-track `trackTensor` transport for strict diagonal foam traces -/

include hT in
/-- Multi-track `PlanarHom.trackTensor` of strict diagonal foam matching traces is supported in
`CohHLE 0` (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictFoamTraceTrackList_cohHLE (tracks : List (Σ m : ℕ, Matching m)) :
    (PlanarHom.trackTensor k (strictFoamTraceTrackList (k := k) P tracks)).CohHLE 0 :=
  PlanarHom.quasiIso_matchingTrackComplexes_cohHLE hT
    (quasiIsomorphic_of_quasiIso (strictFoamTraceTrackTensorComparison_quasiIso hT tracks))

include hT in
/-- Multi-track `PlanarHom.trackTensor` of strict diagonal foam matching traces is supported in
`CohGE 0` (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictFoamTraceTrackList_cohGE (tracks : List (Σ m : ℕ, Matching m)) :
    (PlanarHom.trackTensor k (strictFoamTraceTrackList (k := k) P tracks)).CohGE 0 :=
  PlanarHom.quasiIso_matchingTrackComplexes_cohGE hT
    (quasiIsomorphic_of_quasiIso (strictFoamTraceTrackTensorComparison_quasiIso hT tracks))

include hT in
/-- **Multi-track Brundan–Stroppel bound** for `PlanarHom.trackTensor` of strict diagonal foam
matching traces, given `Field k` and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictFoamTraceTrackList_brundanStroppelBound (tracks : List (Σ m : ℕ, Matching m)) :
    (PlanarHom.trackTensor k
      (strictFoamTraceTrackList (k := k) P tracks)).BrundanStroppelBound := by
  refine PlanarHom.trackTensor_brundanStroppelBound (fun C hC => ?_) (fun C hC => ?_)
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hq => strictFoamTrace_deg_delta hT t.2 hq
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact strictFoamTrace_brundanStroppelBound hT t.2

include hT in
/-- **Multi-track concentration on `δ = 0`** for `PlanarHom.trackTensor` of strict diagonal foam
matching traces, given `Field k` and `hT : Transcendental k P.teeVal`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem strictFoamTraceTrackList_Hdeg_eq_bot (tracks : List (Σ m : ℕ, Matching m))
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (PlanarHom.trackTensor k (strictFoamTraceTrackList (k := k) P tracks)).Hdeg h q = ⊥ :=
  PlanarHom.quasiIso_matchingTrackComplexes_Hdeg_eq_bot hT
    (quasiIsomorphic_of_quasiIso (strictFoamTraceTrackTensorComparison_quasiIso hT tracks)) hq hh

include hT in
/-- **Multi-track Catalan-product rank** in bidegree `(0, 0)` for `PlanarHom.trackTensor` of
strict diagonal foam matching traces, given `Field k` and `hT : Transcendental k P.teeVal`
(paper X, lines 4115–4130). -/
theorem strictFoamTraceTrackList_finrank_Hdeg_zero (tracks : List (Σ m : ℕ, Matching m)) :
    Module.finrank k
        ((PlanarHom.trackTensor k (strictFoamTraceTrackList (k := k) P tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.1).prod :=
  PlanarHom.quasiIso_matchingTrackComplexes_finrank_Hdeg_zero hT
    (quasiIsomorphic_of_quasiIso (strictFoamTraceTrackTensorComparison_quasiIso hT tracks))

end ExternalProductField

end ExoticS4.Gl2.Annular
