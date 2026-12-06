module

public import ExoticS4.Lib.Movie.LeeCollarCover
public import ExoticS4.Lib.Movie.LeePants
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The Lee operation for a connected split saddle graft

The single input of the pair of pants is filled along its circle. Each term
restricts to the same reversal bit on that circle. Substitution combines
the two integer powers in Ren–Willis equation (12) (F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Function TauCeti Metric
open scoped BigOperators ContinuousMap TensorProduct

/-- The incoming circles, indexed by the actual input ball containing each circle
(Ren–Willis l.428–438). -/
abbrev InputCircle {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L) :=
  (i : Fin F.n) × LinkComponent (F.link i)

private theorem exponent_connected {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)
    [Unique (Sheet F)] (out : LinkComponent L → Sheet F) :
    exponent F out default =
      (-sheetEuler F default + Nat.card (LinkComponent L) - Nat.card (InputCircle F)) / 2 := by
  rw [exponent, Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)),
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _))]

open Classical in
private theorem connectedTerms {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)
    [Unique (Sheet F)] (e : EndRadius F) (v : ∀ i, Label (F.link i)) (o : LinkComponent L → Bool) :
    operation F v o = ∑ b : Bool, (∏ i, v i (fun _ => b)) *
      (if (fun _ => b) = o then (if b then (-2 : ℚ) else 2) ^ exponent F e.outputSheet default
        else 0) := by
  rw [operation_apply F e]
  let := Fintype.ofFinite (Sheet F)
  refine Fintype.sum_equiv (Equiv.funUnique (Sheet F) Bool) _ _ ?_
  intro s
  have hs : s = fun _ => s default := funext fun c => congrArg s (Subsingleton.elim c default)
  have ho : s ∘ e.outputSheet = fun _ => s default := congrArg (· ∘ e.outputSheet) hs
  have hi (i : Fin F.n) : s ∘ inputSheet F i = fun _ => s default :=
    congrArg (· ∘ inputSheet F i) hs
  simp only [ho, hi, weight, Fintype.prod_unique, Equiv.funUnique, Equiv.piUnique, Equiv.coe_fn_mk]
  rfl

open Classical in
private theorem connectedTerm {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)
    [Unique (Sheet F)] [Nonempty (LinkComponent L)] (e : EndRadius F)
    (v : ∀ i, Label (F.link i)) (b : Bool) :
    operation F v (fun _ => b) = (∏ i, v i (fun _ => b)) *
      (if b then (-2 : ℚ) else 2) ^ exponent F e.outputSheet default := by
  rw [connectedTerms F e]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    have h : (fun _ : LinkComponent L => c) ≠ fun _ => b := fun h =>
      hc (congrFun h (Classical.choice inferInstance))
    simp [h]
  · simp

variable {L : FramedLink} {B D : BallFilling Label L} {i : Fin B.n}
  {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

private theorem onlyInput (hB : B.n = 1) (j : Fin B.n) : j = i := by
  apply Fin.ext
  have := j.isLt
  have := i.isLt
  omega

private def inputIndex (hB : B.n = 1) : Fin G.n ≃ Fin D.n := by
  letI : IsEmpty {j : Fin B.n // j ≠ i} := ⟨fun j => j.property (onlyInput hB j.val)⟩
  exact (a.trans (Equiv.emptySum _ _)).symm

private theorem inputCard_graft (hB : B.n = 1) (graft : B.IsSubstAlong i G D a) :
    Nat.card (InputCircle D) = Nat.card (InputCircle G) := by
  symm
  refine Nat.card_congr (Equiv.sigmaCongr (inputIndex (a := a) hB) (fun j => ?_))
  have h : G.link j = D.link (inputIndex hB j) := congrArg Sigma.fst (graft.2.1 j).1.symm
  exact Equiv.cast (congrArg LinkComponent h)

private theorem inputCard_shell (hB : B.n = 1) [Unique (LinkComponent (B.link i))] :
    Nat.card (InputCircle B) = 1 := by
  let : Unique (Fin B.n) := ⟨⟨i⟩, onlyInput hB⟩
  have e : InputCircle B ≃ LinkComponent (B.link i) := Equiv.uniqueSigma _
  rw [Nat.card_congr e, Nat.card_unique]

/-- The split saddle replaces the one outgoing circle of the filling by two, and
preserves the incoming circles of the filling (F l.1294–1306; Ren–Willis l.428–438). -/
theorem graft_boundaryCounts (hB : B.n = 1) (graft : B.IsSubstAlong i G D a)
    [Unique (LinkComponent (B.link i))] (hL : Nat.card (LinkComponent L) = 2) :
    (Nat.card (InputCircle B), Nat.card (LinkComponent L)) = (1, 2) ∧
    Nat.card (InputCircle D) = Nat.card (InputCircle G) ∧
    Nat.card (LinkComponent L) = Nat.card (LinkComponent (B.link i)) + 1 := by
  simp only [inputCard_shell (i := i) hB, hL, Nat.card_unique, inputCard_graft hB graft, true_and]

private theorem label_const_eq {u v : Σ K, Label K} (h : u = v) (b : Bool) :
    u.2 (fun _ => b) = v.2 (fun _ => b) := by
  cases h
  rfl

private theorem labelProduct_graft (hB : B.n = 1) (graft : B.IsSubstAlong i G D a) (b : Bool) :
    (∏ j, G.label j (fun _ => b)) = ∏ j, D.label j (fun _ => b) := by
  apply Fintype.prod_equiv (inputIndex (a := a) hB)
  intro j
  exact label_const_eq (graft.2.1 j).1.symm b

private theorem exponent_graft [Unique (Sheet B)] [Unique (Sheet G)] [Unique (Sheet D)]
    [Unique (LinkComponent (B.link i))] (hB : B.n = 1) (graft : B.IsSubstAlong i G D a)
    (shellParity : Even (-sheetEuler B default + (Nat.card (LinkComponent L) : ℤ) - 1))
    (graftEuler : sheetEuler D default = sheetEuler B default + sheetEuler G default)
    (b : EndRadius B) (g : EndRadius G) (d : EndRadius D) :
    exponent D d.outputSheet default =
      exponent G g.outputSheet default + exponent B b.outputSheet default := by
  rw [exponent_connected, exponent_connected, exponent_connected,
    inputCard_graft hB graft, inputCard_shell (i := i) hB,
    (Nat.card_unique : Nat.card (LinkComponent (B.link i)) = 1), graftEuler]
  obtain ⟨m, hm⟩ := shellParity
  omega

open Classical in
private theorem operation_graft_connected_of_euler
    [Unique (Sheet B)] [Unique (Sheet G)] [Unique (Sheet D)] [Unique (LinkComponent (B.link i))]
    (hB : B.n = 1) (graft : B.IsSubstAlong i G D a)
    (shellParity : Even (-sheetEuler B default + (Nat.card (LinkComponent L) : ℤ) - 1))
    (graftEuler : sheetEuler D default = sheetEuler B default + sheetEuler G default) :
    operation D D.label = operation B (Function.update B.label i (operation G G.label)) := by
  funext o
  rw [connectedTerms D (endRadius D), connectedTerms B (endRadius B)]
  apply Finset.sum_congr rfl
  intro b _
  have hp : (∏ j, Function.update B.label i (operation G G.label) j (fun _ => b)) =
      operation G G.label (fun _ => b) := by
    let : Unique (Fin B.n) := ⟨⟨i⟩, onlyInput hB⟩
    rw [Fintype.prod_unique, show (default : Fin B.n) = i from onlyInput hB _]
    simp
  rw [hp, connectedTerm G (endRadius G),
    exponent_graft hB graft shellParity graftEuler (endRadius B) (endRadius G) (endRadius D),
    labelProduct_graft hB graft b]
  by_cases hb : (fun _ => b) = o
  · simp only [hb, ite_true]
    rw [zpow_add₀ (show (if b then (-2 : ℚ) else 2) ≠ 0 by cases b <;> norm_num)]
    ring
  · simp [hb]

/-- Euler additivity on the actual collared graft. The compact regular cuts
supply finite CW models and the radial chart supplies the Mayer–Vietoris cover
(F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem sheetEuler_graft (hG : G.IsInUnitBall) (graft : B.IsSubstAlong i G D a)
    [Subsingleton (Sheet B)] [Subsingleton (Sheet G)] [Subsingleton (Sheet D)]
    (cB : Sheet B) (cG : Sheet G) (cD : Sheet D)
    (seam : linkSupport (B.link i) ≃ₜ Circle) :
    sheetEuler D cD = sheetEuler B cB + sheetEuler G cG := by
  let b := endRadius B
  let d := endRadius D
  have hb := finiteSurfaceType_core B b
  have hi := finiteSurfaceType_core G (unitEndRadius hG)
  have hd := finiteSurfaceType_core D d
  let := hb.finiteCW
  let := hi.finiteCW
  let := hd.finiteCW
  obtain ⟨U, V, hU, hV, hUV, ⟨outer⟩, ⟨inner⟩, ⟨overlap⟩⟩ :=
    exists_graft_openCover graft hG b
  exact sheetEuler_graft_of_openCover hG b d cB cG cD hb.betti_vanish hi.betti_vanish
    hd.betti_vanish hU hV hUV outer inner overlap seam

/-- Gluing along one circle composes the actual orientation sums for connected
pieces whenever the shell exponent has even numerator. This includes the
cases of no retained output circles or no inner input balls
(F l.1294–1306; Ren–Willis Prop. 2.8(5), equation (12)). -/
theorem operation_graft_connected_of_even
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    (hB : B.n = 1) (hG : G.IsInUnitBall) (graft : B.IsSubstAlong i G D a)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (cB : Sheet B)
    (shellParity : Even (-sheetEuler B cB + (Nat.card (LinkComponent L) : ℤ) - 1)) :
    operation D D.label = operation B (Function.update B.label i (operation G G.label)) := by
  let : ConnectedSpace D.surface.carrier := graft_connected graft hG seam
  let : ConnectedSpace (linkSupport (B.link i)) := seam.connectedSpace_iff.mpr inferInstance
  let : Unique (Sheet B) := uniqueOfSubsingleton cB
  let : Unique (Sheet G) := uniqueOfSubsingleton (Classical.choice inferInstance)
  let : Unique (Sheet D) := uniqueOfSubsingleton (Classical.choice inferInstance)
  let : Unique (LinkComponent (B.link i)) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (seam.symm 1))
  exact operation_graft_connected_of_euler hB graft shellParity
    (sheetEuler_graft hG graft default default default seam)

/-- Sew a connected filling with a positive number of input balls into a one-input split
saddle. The input labels are the actual labels preserved by substitution. The
Euler comparison uses the finite compact cores, and the powers and reversal
signs follow in the orientation sum (F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem operation_graft_connected
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    (hB : B.n = 1) (_positive : 0 < G.n) (hG : G.IsInUnitBall)
    (graft : B.IsSubstAlong i G D a) (hL : Nat.card (LinkComponent L) = 2)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (b : EndRadius B)
    (pants : Core B b.radius ≃ₜ planarSurface 2) :
    operation D D.label = operation B (Function.update B.label i (operation G G.label)) := by
  let cB : Sheet B := Classical.choice inferInstance
  refine operation_graft_connected_of_even hB hG graft seam cB ⟨1, ?_⟩
  rw [sheetEuler_of_planarPants B b cB pants, hL]
  norm_num

/-- Read every output orientation of the one-input split saddle in the indicated
circle order. The agreement and reversal coefficients are `2` and `-2`; the
mixed cases vanish (F l.1294–1306; Ren–Willis equations (11)–(12)). -/
theorem operation_split_coordinates
    [Unique (Sheet B)] [Unique (LinkComponent (B.link i))]
    (hB : B.n = 1) (b : EndRadius B) (pants : Core B b.radius ≃ₜ planarSurface 2)
    (out : Bool ≃ LinkComponent L) (v : ∀ j, Label (B.link j)) (σ : Bool → Bool) :
    operation B v (σ ∘ out.symm) =
      if σ false = σ true then (if σ false then -2 else 2) * v i (fun _ => σ false)
      else 0 := by
  classical
  have hprod (c : Bool) : (∏ j, v j (fun _ => c)) = v i (fun _ => c) :=
    Finset.prod_eq_single i (fun j _ hj => (hj (onlyInput hB j)).elim)
      (fun hi => (hi (Finset.mem_univ i)).elim)
  have hcard : Nat.card (LinkComponent L) = 2 :=
    (Nat.card_congr out).symm.trans (by rw [Nat.card_eq_fintype_card]; decide)
  have hexp : exponent B b.outputSheet default = 1 := by
    rw [exponent_connected, sheetEuler_of_planarPants B b default pants, hcard,
      inputCard_shell (i := i) hB]
    norm_num
  have hmatch (c : Bool) : (fun _ => c) = σ ∘ out.symm ↔
      c = σ false ∧ σ false = σ true := by
    constructor
    · intro h
      exact ⟨by simpa using congrFun h (out false), by
        have hf : c = σ false := by simpa using congrFun h (out false)
        have ht : c = σ true := by simpa using congrFun h (out true)
        exact hf.symm.trans ht⟩
    · rintro ⟨hc, he⟩
      funext y
      change c = σ (out.symm y)
      cases out.symm y <;> simp_all
  rw [connectedTerms B b]
  simp only [hexp, zpow_one, hprod, hmatch]
  by_cases hs : σ false = σ true
  · rw [ite_eq_left hs, Finset.sum_eq_single (σ false)]
    · simp [hs, mul_comm]
    · intro c _ hc
      simp [hc]
    · simp
  · simp [hs]

/-- In the genus-two example with one incoming and two outgoing circles, the graft
has Euler number `−5`. Its two constant output orientations have signed factors
`8` and `−8` (F l.1294–1306; Ren–Willis l.428–438). -/
theorem operation_genusTwo_split_coefficients (D : BallFilling Label L) [Unique (Sheet D)]
    (hχ : sheetEuler D default = -5) (hIn : Nat.card (InputCircle D) = 1)
    (hOut : Nat.card (LinkComponent L) = 2) (b : Bool) :
    operation D D.label (fun _ => b) = (∏ j, D.label j (fun _ => b)) *
      (if b then (-8 : ℚ) else 8) := by
  let : Nonempty (LinkComponent L) := (Nat.card_pos_iff.mp (by simp [hOut])).1
  rw [connectedTerm D (endRadius D), exponent_connected, hχ, hIn, hOut]
  cases b <;> norm_num

/-- Multiply the two Lee coordinate functions on a supplied disjoint boundary reading.
The resulting map extends the product on pure labels to all tensor labels
(F l.1294–1306, 1351–1354). -/
def splitOrientationLabels {K M : FramedLink}
    (split : LinkComponent M ≃ LinkComponent L ⊕ LinkComponent K) :
    Label L ⊗[ℚ] Label K →ₗ[ℚ] Label M :=
  TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun x y o => x (o ∘ split.symm ∘ Sum.inl) * y (o ∘ split.symm ∘ Sum.inr))
    (fun _ _ _ => funext fun _ => add_mul _ _ _)
    (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _)
    (fun _ _ _ => funext fun _ => mul_left_comm _ _ _))

/-- The split reading evaluates separated orientations by the product of their
coefficients (F l.1294–1306). -/
@[simp] theorem splitOrientationLabels_tmul {K M : FramedLink}
    (split : LinkComponent M ≃ LinkComponent L ⊕ LinkComponent K)
    (x : Label L) (y : Label K) (o : LinkComponent M → Bool) :
    splitOrientationLabels split (x ⊗ₜ[ℚ] y) o =
      x (o ∘ split.symm ∘ Sum.inl) * y (o ∘ split.symm ∘ Sum.inr) :=
  by simp [splitOrientationLabels]

/-- The disjoint spectator's actual operation, multiplied by a fixed label on the
other outgoing link under the supplied split boundary reading (F l.1294–1306). -/
def operationWithSpectator {K M : FramedLink} (S : BallFilling Label K)
    (split : LinkComponent M ≃ LinkComponent L ⊕ LinkComponent K) (x : Label L) :
    ((j : Fin S.n) → Label (S.link j)) →ₘₗ[ℚ] Label M :=
  LinearMap.compMultilinearMap
    ((splitOrientationLabels split).comp (TensorProduct.mk ℚ (Label L) (Label K) x))
    (operation S)

/-- The connected graft equality extends to every tuple of labels of the disjoint
spectator in split coordinates. In particular, sums and scalar multiples of spectator
inputs satisfy the equality by multilinearity (F l.1294–1306, 1351–1354). -/
theorem operation_graft_connected_with_spectator {K M : FramedLink} (S : BallFilling Label K)
    (split : LinkComponent M ≃ LinkComponent L ⊕ LinkComponent K)
    (graftLaw : operation D D.label =
      operation B (Function.update B.label i (operation G G.label))) :
    operationWithSpectator S split (operation D D.label) =
      operationWithSpectator S split
        (operation B (Function.update B.label i (operation G G.label))) :=
  congrArg (operationWithSpectator S split) graftLaw

end ExoticS4.Movie.LeeFilling
