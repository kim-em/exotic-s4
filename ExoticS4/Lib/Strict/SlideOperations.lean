module

public import ExoticS4.Lib.Strict.QGraded
public import ExoticS4.Lib.Homological.DGCat.BarHigher
public import ExoticS4.Lib.Homological.RelativeBound

/-!
# Realizing quantum-graded cochains on bar tensors

F lines 1334–1383 and 2587–2595. The completed transformation tower evaluates
arrows starting at the initial object of a string. The endpoint bar consumes the
same string from its terminal object. The construction below evaluates the same
cochain on the actual tensor, with homogeneous decomposition of each letter.
The coefficient is an arbitrary morphism from the exterior object.
-/

public noncomputable section

namespace ExoticS4.Strict

open DGCat DirectSum TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C D : DGCat k}
variable {N : Type} [AddCommGroup N] [Module k N]

private theorem Fam.iter_cofree (W : Fam C.grLin) (n : ℕ) :
    W.cofree.iter n = W.iter (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Fam.iter, ih]

private abbrev Endpoint (L : C.LeftModule) (W : C.grLin.Obj → Fam C.grLin)
    (a : C.grLin.Obj) (N : Type) [AddCommGroup N] [Module k N] :=
  ∀ s, (W s).X a →ₗ[k] (L.obj s.1).V →ₗ[k] N

private def lastArrow {L : C.LeftModule} {W : C.grLin.Obj → Fam C.grLin}
    {a b : C.grLin.Obj} (f : C.grLin.Hom b a) :
    Endpoint L W a N →ₗ[k] Endpoint L (fun s => (W s).cofree) b N where
  toFun F s := (F s).comp ((LinearMap.applyₗ (R := k) f).comp (LinearMap.proj a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mapLastArrow {L : C.LeftModule} {W : C.grLin.Obj → Fam C.grLin}
    {a b : C.grLin.Obj} {T : Type} [AddCommGroup T] [Module k T]
    (eval : T →ₗ[k] Endpoint L (fun s => (W s).cofree) b N →ₗ[k] N) :
    C.grLin.Hom b a →ₗ[k] T →ₗ[k] Endpoint L W a N →ₗ[k] N :=
  LinearMap.mk₂ k (fun f t => (eval t).comp (lastArrow f))
    (fun f g t => LinearMap.ext fun F => by
      change eval t (lastArrow (f + g) F) = eval t (lastArrow f F) + eval t (lastArrow g F)
      rw [← map_add]
      congr 1
      funext s
      exact LinearMap.ext fun z => by
        change F s (z a (f + g)) = F s (z a f) + F s (z a g)
        rw [map_add, map_add])
    (fun r f t => LinearMap.ext fun F => by
      change eval t (lastArrow (r • f) F) = r • eval t (lastArrow f F)
      rw [← map_smul]
      congr 1
      funext s
      exact LinearMap.ext fun z => by
        change F s (z a (r • f)) = r • F s (z a f)
        rw [map_smul, map_smul])
    (fun f x y => by simp only [map_add, LinearMap.add_comp])
    (fun r f x => by simp only [map_smul, LinearMap.smul_comp])

/-- View a homogeneous arrow as a map between formal quantum shifts. -/
@[expose] def shiftLetter (a : C.grLin.Obj) (b : C.Obj) (p : ℤ × ℤ) (hp : p.1 = 0) :
    (C.Hom b a.1).deg p.1 p.2 →ₗ[k] C.grLin.Hom (b, a.2 - p.2) a where
  toFun f := ⟨f.val, by
    change f.val ∈ (C.Hom b a.1).deg 0 (a.2 - (a.2 - p.2))
    simpa only [hp, sub_sub_cancel] using f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lastCochains (n : ℕ) (W : C.grLin.Obj → Fam C.grLin)
    (φ : ∀ s, ((W s).iter (n + 1)).X s) : ∀ s, (((W s).cofree).iter n).X s :=
  fun s => cast (congrArg (fun M : Fam C.grLin => M.X s) (Fam.iter_cofree (W s) n).symm) (φ s)

private def evaluateWord (L : C.LeftModule) :
    ∀ (n : ℕ) (W : C.grLin.Obj → Fam C.grLin) (a : C.grLin.Obj),
      (∀ s, ((W s).iter n).X s) →
      (barT L n a.1).V →ₗ[k] Endpoint L W a N →ₗ[k] N
  | 0, W, a, φ =>
    LinearMap.mk₂ k (fun x F => F a (φ a) x)
      (fun x y F => map_add _ _ _) (fun r x F => map_smul _ _ _)
      (fun x F G => rfl) (fun r x F => rfl)
  | n + 1, W, a, φ => by
    classical
    exact DirectSum.toModule k C.Obj _ fun b =>
      TensorProduct.lift
        ((DirectSum.toModule k (ℤ × ℤ) _ fun p =>
          if hp : p.1 = 0 then
            (mapLastArrow (evaluateWord L n (fun s => (W s).cofree) (b, a.2 - p.2)
              (lastCochains n W φ))).comp (shiftLetter a b p hp)
          else 0).comp (C.Hom b a.1).decomp.symm.toLinearMap)

set_option maxHeartbeats 1200000 in
-- Compare the nested dependent direct sums before simplifying the homogeneous summand.
private theorem evaluateWord_gen (L : C.LeftModule) (n : ℕ)
    (W : C.grLin.Obj → Fam C.grLin) (a : C.grLin.Obj) (b : C.Obj)
    (φ : ∀ s, ((W s).iter (n + 1)).X s)
    (F : Endpoint L W a N) {f : (C.Hom b a.1).V} {q : ℤ}
    (hf : f ∈ (C.Hom b a.1).deg 0 q) (x : (barT L n b).V) :
    evaluateWord L (n + 1) W a φ (barGen C (barT L n) a.1 b f x) F =
      evaluateWord L n (fun s => (W s).cofree) (b, a.2 - q) (lastCochains n W φ) x
        (lastArrow (shiftLetter a b (0, q) rfl ⟨f, hf⟩) F) := by
  classical
  rw [evaluateWord]
  erw [barGen_apply, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  let H (p : ℤ × ℤ) :
      (C.Hom b a.1).deg p.1 p.2 →ₗ[k] (barT L n b).V →ₗ[k] Endpoint L W a N →ₗ[k] N :=
    if hp : p.1 = 0 then
      (mapLastArrow (evaluateWord L n (fun s => (W s).cofree) (b, a.2 - p.2)
        (lastCochains n W φ))).comp (shiftLetter a b p hp)
    else 0
  change DirectSum.toModule k (ℤ × ℤ) _ H ((C.Hom b a.1).decomp.symm f) x F = _
  rw [(C.Hom b a.1).decomp_symm_of_mem (0, q) hf]
  erw [DirectSum.toModule_lof]
  dsimp only [H]
  rw [dite_eq_left rfl]
  rfl

set_option maxHeartbeats 1200000 in
-- The induction compares two evaluators with different exterior coefficient modules.
private theorem evaluateWord_natural (hC : C.IsLinear) {L L' : C.LeftModule}
    {N' : Type} [AddCommGroup N'] [Module k N']
    (γ : ∀ a, (L.obj a).V →ₗ[k] (L'.obj a).V) (u : N →ₗ[k] N') :
    ∀ (n : ℕ) (W : C.grLin.Obj → Fam C.grLin) (a : C.grLin.Obj)
      (φ : ∀ s, ((W s).iter n).X s) (F : Endpoint L W a N) (J : Endpoint L' W a N'),
      (∀ s z x, u (F s z x) = J s z (γ s.1 x)) →
      ∀ x : (barT L n a.1).V,
        u (evaluateWord L n W a φ x F) =
          evaluateWord L' n W a φ (mapT false γ n a.1 x) J := by
  intro n
  induction n with
  | zero =>
    intro W a φ F J h x
    exact h a (φ a) x
  | succ n ih =>
    intro W a φ F J h x
    let l := u ∘ₗ (LinearMap.applyₗ (R := k) F).comp (evaluateWord L (n + 1) W a φ)
    let r := (LinearMap.applyₗ (R := k) J).comp
      ((evaluateWord L' (n + 1) W a φ).comp (mapT false γ (n + 1) a.1))
    suffices hlr : l = r from LinearMap.congr_fun hlr x
    refine barStep_ext fun b f y => ?_
    refine Submodule.iSup_induction _
      (motive := fun f => l (barGen C (barT L n) a.1 b f y) =
        r (barGen C (barT L n) a.1 b f y)) (hC.mem_hPart b a.1 f) ?_ ?_ ?_
    · intro q f hf
      have hm : mapT false γ (n + 1) a.1 (barGen C (barT L n) a.1 b f y) =
          barGen C (barT L' n) a.1 b f (mapT false γ n b y) := by
        exact mapStep_gen false (mapT false γ n) a.1 b f y
      change u (evaluateWord L (n + 1) W a φ (barGen C (barT L n) a.1 b f y) F) =
        evaluateWord L' (n + 1) W a φ (mapT false γ (n + 1) a.1
          (barGen C (barT L n) a.1 b f y)) J
      erw [hm, evaluateWord_gen L n W a b φ F hf, evaluateWord_gen L' n W a b φ J hf]
      exact ih (fun s => (W s).cofree) (b, a.2 - q) (lastCochains n W φ)
        (lastArrow (shiftLetter a b (0, q) rfl ⟨f, hf⟩) F)
        (lastArrow (shiftLetter a b (0, q) rfl ⟨f, hf⟩) J) (fun s _ x => h s _ x) y
    · simp only [map_zero, LinearMap.zero_apply]
    · intro f g hf hg
      simp only [map_add, LinearMap.add_apply, hf, hg]

/-- The Hom coefficients for one exterior object, acted on by a functor via
postcomposition at the inside endpoint. -/
abbrev exteriorHom (U : DGFunctor C D) (e : D.Obj) : C.LeftModule :=
  U.restrictLeft (D.yoneda e)

/-- Evaluate all arities of a quantum-graded transformation cochain on actual
shifted bar tensors. The terminal quantum label is the reference for the word.
The result does not discard the exterior coefficient. -/
def slideOperationsOfCochain (hC : C.IsLinear) (U V : DGFunctor C D) (e : D.Obj)
    (φ : (qCoeff hC U V).tower.Tot) (terminal : ℤ) :
    BarHigher.Operations (exteriorHom U e) (exteriorHom V e) :=
  fun n a =>
    let finish : Endpoint (exteriorHom U e) (qCoeff hC U V).B (a, terminal)
        (D.Hom e (V.obj a)).V :=
      fun s => D.compL e (U.obj s.1) (V.obj a)
    (LinearMap.applyₗ (R := k) finish).comp
      (evaluateWord (exteriorHom U e) n (qCoeff hC U V).B (a, terminal) (φ n))

/-- Precomposition by an arbitrary exterior arrow commutes with all arities.
The earlier and later exterior labels remain in the source and target Hom modules. -/
theorem slideOperationsOfCochain_exterior (hC : C.IsLinear) (U V : DGFunctor C D)
    (φ : (qCoeff hC U V).tower.Tot) (terminal : ℤ) (n : ℕ)
    (a : C.Obj) (e e' : D.Obj) (g : (D.Hom e' e).V)
    (x : (barT (exteriorHom U e) n a).V) :
    D.compL e' e (V.obj a) (slideOperationsOfCochain hC U V e φ terminal n a x) g =
      slideOperationsOfCochain hC U V e' φ terminal n a
        (mapT false (L := exteriorHom U e) (L' := exteriorHom U e')
          (fun b => (D.compL e' e (U.obj b)).flip g) n a x) :=
  evaluateWord_natural hC (L := exteriorHom U e) (L' := exteriorHom U e')
    (fun b => (D.compL e' e (U.obj b)).flip g) ((D.compL e' e (V.obj a)).flip g)
    n (qCoeff hC U V).B (a, terminal) (φ n)
    (fun s => D.compL e (U.obj s.1) (V.obj a))
    (fun s => D.compL e' (U.obj s.1) (V.obj a))
    (fun s z y => D.compL_assoc e' e (U.obj s.1) (V.obj a) g y z) x

/-- Only the cochain at the given bar length contributes. A transfer that retains
a prescribed prefix therefore retains its realized endpoint operations. -/
theorem slideOperationsOfCochain_congr (hC : C.IsLinear) (U V : DGFunctor C D) (e : D.Obj)
    (φ ψ : (qCoeff hC U V).tower.Tot) (terminal : ℤ) (n : ℕ) (a : C.Obj)
    (h : φ n = ψ n) :
    slideOperationsOfCochain hC U V e φ terminal n a =
      slideOperationsOfCochain hC U V e ψ terminal n a := by
  unfold slideOperationsOfCochain
  rw [h]

/-- At length zero the transferred component acts by composition, with the
exterior arrow still as input (F l.1325–1328). -/
theorem slideOperationsOfCochain_zero (hC : C.IsLinear) (U V : DGFunctor C D) (e : D.Obj)
    (φ : (qCoeff hC U V).tower.Tot) (terminal : ℤ) (a : C.Obj)
    (x : (D.Hom e (U.obj a)).V) :
    slideOperationsOfCochain hC U V e φ terminal 0 a x =
      D.compL e (U.obj a) (V.obj a) (φ 0 (a, terminal)) x := by
  unfold slideOperationsOfCochain evaluateWord
  rfl

/-- At length one the actual shifted bar generator evaluates the one-arrow
cochain. In the S5 convention this column is the negative of the displayed
movie homotopy. -/
theorem slideOperationsOfCochain_one (hC : C.IsLinear) (U V : DGFunctor C D) (e : D.Obj)
    (φ : (qCoeff hC U V).tower.Tot) (terminal : ℤ) (a b : C.Obj)
    {f : (C.Hom a b).V} {q : ℤ} (hf : f ∈ (C.Hom a b).deg 0 q)
    (x : (D.Hom e (U.obj a)).V) :
    slideOperationsOfCochain hC U V e φ terminal 1 b
      (barGen C (exteriorHom U e).obj b a f x) =
      D.compL e (U.obj a) (V.obj b)
        (φ 1 (a, terminal - q) (b, terminal)
          (shiftLetter (b, terminal) a (0, q) rfl ⟨f, hf⟩)) x := by
  change evaluateWord (exteriorHom U e) 1 (qCoeff hC U V).B (b, terminal) (φ 1)
    (barGen C (barT (exteriorHom U e) 0) b a f x) _ = _
  rw [evaluateWord_gen (exteriorHom U e) 0 _ (b, terminal) a _ _ hf]
  rfl

/-- At length two the cochain receives the earlier arrow first, as in T2.
The exterior coefficient occurs only in the final composition. -/
theorem slideOperationsOfCochain_two (hC : C.IsLinear) (U V : DGFunctor C D) (e : D.Obj)
    (φ : (qCoeff hC U V).tower.Tot) (terminal : ℤ) (a b c : C.Obj)
    {f : (C.Hom a b).V} {g : (C.Hom b c).V} {q r : ℤ}
    (hf : f ∈ (C.Hom a b).deg 0 q) (hg : g ∈ (C.Hom b c).deg 0 r)
    (x : (D.Hom e (U.obj a)).V) :
    slideOperationsOfCochain hC U V e φ terminal 2 c
      (barGen C (barT (exteriorHom U e) 1) c b g (barGen C (exteriorHom U e).obj b a f x)) =
    D.compL e (U.obj a) (V.obj c)
      (φ 2 (a, terminal - r - q) (b, terminal - r)
        (shiftLetter (b, terminal - r) a (0, q) rfl ⟨f, hf⟩)
        (c, terminal) (shiftLetter (c, terminal) b (0, r) rfl ⟨g, hg⟩)) x := by
  change evaluateWord (exteriorHom U e) 2 (qCoeff hC U V).B (c, terminal) (φ 2)
    (barGen C (barT (exteriorHom U e) 1) c b g (barGen C (exteriorHom U e).obj b a f x)) _ = _
  rw [evaluateWord_gen (exteriorHom U e) 1 _ (c, terminal) b _ _ hg]
  erw [evaluateWord_gen (exteriorHom U e) 0 _ (b, terminal - r) a _ _ hf]
  rfl

private theorem exteriorHom_actL (V : DGFunctor C D) (e : D.Obj) (a b : C.Obj)
    (f : (C.Hom a b).V) (x : ((exteriorHom V e).obj a).V) :
    (exteriorHom V e).actL a b f x =
      D.compL e (V.obj a) (V.obj b) ((V.map a b).f f) x := by
  change (D.comp e (V.obj a) (V.obj b)).f
    (TensorProduct.map (V.map a b).f LinearMap.id (f ⊗ₜ x)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, D.compL_apply]

set_option maxHeartbeats 1000000 in
-- The proof evaluates the cochain and the representable actions at two quantum labels.
/-- The first bar equation is a homotopy naturality equation. If zero-arity
components are independent of the common quantum label, both faces use the same
chosen label. This is the length-one convention tested by S5. -/
theorem slideOperationsOfCochain_one_boundary (hC : C.IsLinear) (U V : DGFunctor C D)
    (e : D.Obj) (φ : (qCoeff hC U V).tower.Tot)
    (hφ : φ ∈ (qCoeff hC U V).tower.totDeg 0) (hD : (qCoeff hC U V).tower.D φ = 0)
    (hshift : ∀ (a : C.Obj) (i j : ℤ), φ 0 (a, i) = φ 0 (a, j))
    (terminal : ℤ) (a b : C.Obj) {f : (C.Hom a b).V} {q : ℤ}
    (hf : f ∈ (C.Hom a b).deg 0 q) (x : (D.Hom e (U.obj a)).V) :
    let T := slideOperationsOfCochain hC U V e φ terminal
    ((exteriorHom V e).obj b).d (T 1 b (barGen C (exteriorHom U e).obj b a f x)) +
      T 1 b (barGen C (exteriorHom U e).obj b a f ((D.Hom e (U.obj a)).d x)) =
    T 0 b (D.compL e (U.obj a) (U.obj b) ((U.map a b).f f) x) -
      (exteriorHom V e).actL a b f (T 0 a x) := by
  dsimp only
  let a' : C.grLin.Obj := (a, terminal - q)
  let b' : C.grLin.Obj := (b, terminal)
  let f' : C.grLin.Hom a' b' := shiftLetter b' a (0, q) rfl ⟨f, hf⟩
  let y := φ 1 a' b' f'
  have hy : y ∈ (D.Hom (U.obj a) (V.obj b)).deg (-1) (terminal - (terminal - q)) :=
    hφ 1 a' b' f'
  have hs : (D.Hom (U.obj a) (V.obj b)).sgn y = -y := by
    simpa only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
      one_smul] using (D.Hom (U.obj a) (V.obj b)).sgn_deg (-1) _ y hy
  have hd : (D.Hom (U.obj a) (V.obj b)).d y =
      D.compL (U.obj a) (U.obj b) (V.obj b) (φ 0 b') ((U.map a b).f f) -
        D.compL (U.obj a) (V.obj a) (V.obj b) ((V.map a b).f f) (φ 0 a') :=
    ((qCoeff hC U V).natural_of_cocycle hD a' b' f').2
  rw [slideOperationsOfCochain_one hC U V e φ terminal a b hf,
    slideOperationsOfCochain_one hC U V e φ terminal a b hf,
    slideOperationsOfCochain_zero, slideOperationsOfCochain_zero]
  change (D.Hom e (V.obj b)).d (D.compL e (U.obj a) (V.obj b) y x) +
    D.compL e (U.obj a) (V.obj b) y ((D.Hom e (U.obj a)).d x) = _
  rw [D.d_compL, hs, hd, exteriorHom_actL]
  dsimp only [a', b']
  rw [hshift a (terminal - q) terminal]
  simp only [map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply, D.compL_assoc]
  abel

end ExoticS4.Strict
