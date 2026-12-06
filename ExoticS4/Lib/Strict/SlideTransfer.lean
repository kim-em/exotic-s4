module

public import ExoticS4.Lib.Strict.SlideOperations
public import ExoticS4.Lib.Strict.QTransfer
public import ExoticS4.Lib.Strict.BarTransferSigns

/-!
# Matching-Hom transfer on the endpoint bar

F lines 1334–1383. The linear contraction extends the marked prefix through
arbitrary lengths. Endpoint evaluation preserves the prefix, and the first
two equations use the shifted-bar signs tested by S5 and T2.
-/

public noncomputable section

namespace ExoticS4.Strict

open DGCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Apply the matching-Hom contraction in every arity after the chosen prefix,
then realize the resulting cochain with the exterior Hom coefficient. -/
def transferredSlideOperations (hC : C.IsLinear) (U V : DGFunctor C D)
    (R : QTransferData U V) (e : D.Obj) (terminal : ℤ) (m : ℕ)
    (seed : (qCoeff hC U V).tower.Tot) :
    BarHigher.Operations (exteriorHom U e) (exteriorHom V e) :=
  slideOperationsOfCochain hC U V e (R.extend hC m seed) terminal

/-- Every compatible specified component is retained exactly by the transfer.
For a prefix through length two this preserves both S5 and T2 representatives
once they are identified with the matching-Hom cochains. -/
theorem transferredSlideOperations_prefix (hC : C.IsLinear) (U V : DGFunctor C D)
    (R : QTransferData U V) (e : D.Obj) (terminal : ℤ) {m : ℕ} (hm : 2 ≤ m)
    (seed : (qCoeff hC U V).tower.Tot)
    (hdeg : ∀ s < m, seed s ∈ (qCoeff hC U V).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m, (qCoeff hC U V).tower.D seed s = 0)
    {n : ℕ} (hn : n < m) (a : C.Obj) :
    transferredSlideOperations hC U V R e terminal m seed n a =
      slideOperationsOfCochain hC U V e seed terminal n a :=
  slideOperationsOfCochain_congr hC U V e _ _ terminal n a
    ((R.extend_spec hC hm seed hdeg hclosed n).2.2 hn)

set_option maxHeartbeats 800000 in
-- The cochain and suspended tensor expressions use different dependent object labels.
/-- At length two the cochain differential is composite minus paste in the
shifted-bar convention. In the T2 data this is the boundary of the negative
of the displayed primitive. The earlier terminal label follows the degree
of the final arrow. -/
theorem slideOperationsOfCochain_two_boundary (hC : C.IsLinear) (U V : DGFunctor C D)
    (e : D.Obj) (φ : (qCoeff hC U V).tower.Tot)
    (hφ : φ ∈ (qCoeff hC U V).tower.totDeg 0) (hD : (qCoeff hC U V).tower.D φ = 0)
    (terminal : ℤ) (a b c : C.Obj) {f : (C.Hom a b).V} {g : (C.Hom b c).V} {q r : ℤ}
    (hf : f ∈ (C.Hom a b).deg 0 q) (hg : g ∈ (C.Hom b c).deg 0 r)
    (x : (D.Hom e (U.obj a)).V) :
    let a' : C.grLin.Obj := (a, terminal - r - q)
    let b' : C.grLin.Obj := (b, terminal - r)
    let c' : C.grLin.Obj := (c, terminal)
    let f' : C.grLin.Hom a' b' := shiftLetter b' a (0, q) rfl ⟨f, hf⟩
    let g' : C.grLin.Hom b' c' := shiftLetter c' b (0, r) rfl ⟨g, hg⟩
    let T := slideOperationsOfCochain hC U V e φ terminal
    let composite : (D.Hom (U.obj a) (V.obj c)).V := φ 1 a' c' (comp₂ C.grLin a' b' c' g' f')
    let word := fun y => barGen C (barT (exteriorHom U e) 1) c b g
      (barGen C (exteriorHom U e).obj b a f y)
    ((exteriorHom V e).obj c).d (T 2 c (word x)) -
      T 2 c (word ((D.Hom e (U.obj a)).d x)) =
    D.compL e (U.obj a) (V.obj c)
      (composite -
        D.compL (U.obj a) (U.obj b) (V.obj c) (φ 1 b' c' g') ((U.map a b).f f) -
        D.compL (U.obj a) (V.obj b) (V.obj c) ((V.map b c).f g) (φ 1 a' b' f')) x := by
  dsimp only
  let a' : C.grLin.Obj := (a, terminal - r - q)
  let b' : C.grLin.Obj := (b, terminal - r)
  let c' : C.grLin.Obj := (c, terminal)
  let f' : C.grLin.Hom a' b' := shiftLetter b' a (0, q) rfl ⟨f, hf⟩
  let g' : C.grLin.Hom b' c' := shiftLetter c' b (0, r) rfl ⟨g, hg⟩
  let y := φ 2 a' b' f' c' g'
  let M := qCoeff hC U V
  have hy : y ∈ (D.Hom (U.obj a) (V.obj c)).deg (-2) (terminal - (terminal - r - q)) :=
    hφ 2 a' b' f' c' g'
  have hs : (D.Hom (U.obj a) (V.obj c)).sgn y = y := by
    have hsign : Int.negOnePow (-2) = 1 := Int.negOnePow_even _ ⟨-1, by decide⟩
    simpa only [hsign, Units.val_one, one_smul] using
      (D.Hom (U.obj a) (V.obj c)).sgn_deg (-2) _ y hy
  have hD2 : (Tower.sign 2 : k) • M.dv 2 (φ 2) + M.δ 1 (φ 1) = 0 :=
    (M.tower.D_succ φ 1).symm.trans (congrFun hD 2)
  have hsign : (Tower.sign 2 : k) = 1 := by norm_num [Tower.sign]
  rw [hsign, one_smul] at hD2
  have he := congrArg (fun z : M.Col 2 => z a' b' f' c' g') hD2
  let defect : (D.Hom (U.obj a) (V.obj c)).V := M.δ 1 (φ 1) a' b' f' c' g'
  change (D.Hom (U.obj a) (V.obj c)).d y + defect = 0 at he
  let w₀ : (D.Hom (U.obj a) (V.obj c)).V := φ 1 a' c' (comp₂ C.grLin a' b' c' g' f')
  let w₁ := D.compL (U.obj a) (U.obj b) (V.obj c) (φ 1 b' c' g') ((U.map a b).f f)
  let w₂ := D.compL (U.obj a) (V.obj b) (V.obj c) ((V.map b c).f g) (φ 1 a' b' f')
  have hdefect : defect = w₁ - w₀ + w₂ := M.delta_one_apply (φ 1) f' g'
  rw [hdefect] at he
  have hd : (D.Hom (U.obj a) (V.obj c)).d y = w₀ - w₁ - w₂ := by
    rw [eq_neg_of_add_eq_zero_left he]
    abel
  rw [slideOperationsOfCochain_two hC U V e φ terminal a b c hf hg,
    slideOperationsOfCochain_two hC U V e φ terminal a b c hf hg]
  change (D.Hom e (V.obj c)).d (D.compL e (U.obj a) (V.obj c) y x) -
      D.compL e (U.obj a) (V.obj c) y ((D.Hom e (U.obj a)).d x) =
    D.compL e (U.obj a) (V.obj c) (w₀ - w₁ - w₂) x
  rw [D.d_compL, hs, hd, add_sub_cancel_right]

end ExoticS4.Strict
