module

public import ExoticS4.Lib.Annular.BandMateHomotopy
public import ExoticS4.Lib.Strict.SlideMarkedPrefix

/-!
# The mixed counit in the normalized end

A bimodule cylinder is strict in its two input actions. Evaluating the old
representer gives the object part of a transformation of the two right
adjoints. Its one-arrow boundary vanishes by the *two* bimodule laws.
On a linear matching chart with a contraction of the coefficient Homs, the
completed normalized end compares all lengths simultaneously. The end test
below allows independently chosen higher components in both chain maps.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.NormalizedAdjunction

open DGCat EndpointBar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C D : DGCat k} {F : DGFunctor C D}
  {U V : DGFunctor D C}

variable (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget U)
  ((Bimodule.diagonal C).restrictTarget V))

/-- The comparison is natural at the second end as well. Evaluate the two
module actions on the old representer identity (F 819–826, 843–852). -/
theorem representer_natural (a b : D.Obj) (f : (D.Hom a b).V) :
    C.compL _ _ _ ((V.map a b).f f) (representerValue P a) =
      C.compL _ _ _ (representerValue P b) ((U.map a b).f f) := by
  have left := P.natural_left (U.obj a) a b f (C.id (U.obj a))
  have right := P.natural_right (U.obj a) (U.obj b) b (C.id (U.obj b)) ((U.map a b).f f)
  change (P.app _ _).f (C.compL _ _ _ ((U.map a b).f f) (C.id _)) = _ at left
  change (P.app _ _).f (C.compL _ _ _ (C.id _) ((U.map a b).f f)) = _ at right
  rw [C.compL_id] at left
  rw [C.id_compL] at right
  exact left.symm.trans right

/-- The prescribed first homotopy for a strict two-input cylinder is zero.
This uses naturality of its computed matrix, including on noncycles
(F 817–826, 849–855). -/
def kernelPrefix : SignedMoviePrefix U V where
  slide := representerValue P
  slide_deg a := (P.app _ a).deg_le 0 0 (C.id_deg _)
  slide_closed a := (P.app _ a).map_closed (C.id_closed _)
  homotopy _ _ := 0
  homotopy_deg _ _ _ _ _ := zero_mem _
  homotopy_id _ := rfl
  homotopy_boundary a b f := (map_zero _).trans (sub_eq_zero.mpr (representer_natural P a b f)).symm

variable (linear : D.IsLinear) (R : QTransferData U V)
local notation "EndT" => normalizedTower U V linear

/-- The normalized cochain of the strict cylinder on every matching string
(F 827–855). Strict naturality makes every positive-length component zero. -/
def kernelCochain : (EndT).Tot
  | 0 => representerValue P
  | _ + 1 => 0

/-- The strict cylinder extends on all matching strings, without choosing a
contraction or higher fillers (F 827–855). -/
def kernelCycle : (EndT).cycles 0 := by
  refine ⟨kernelCochain P linear, (fun n => ?_), LinearMap.mem_ker.mpr ?_⟩
  · cases n with
    | zero => exact ⟨fun a _ => (kernelPrefix P).slide_deg a, fun _ _ => Submodule.mem_top⟩
    | succ n => exact zero_mem _
  · funext n
    cases n with
    | zero =>
      rw [Tower.D_zero]
      exact funext (kernelPrefix P).slide_closed
    | succ n =>
      rw [Tower.D_succ]
      cases n with
      | zero =>
        funext b a
        refine LinearMap.ext fun f => ?_
        change (Tower.sign 1 : k) • (C.Hom (U.obj a) (V.obj b)).d 0 +
          (C.compL _ _ _ ((V.map a b).f f) (representerValue P a) +
          -C.compL _ _ _ (representerValue P b) ((U.map a b).f f)) = 0
        simp [representer_natural P]
      | succ n => simp [kernelCochain, map_zero]

/-- Realize the strict signed kernel on the full bar of its other free input.
The degree and differential equations hold for each length, including both
end actions (F 825–826, 837–852). -/
def kernelBar (z : C.Obj) (a : D.Obj) :
    CoherentBar.Map (BarHigher.leftData (exteriorHom U z) a)
      (BarHigher.leftData (exteriorHom V z) a) :=
  coherentOfCocycle U V linear z (kernelCycle P linear).val
    (fun n => ((kernelCycle P linear).property.1 n).1)
    (LinearMap.mem_ker.mp (kernelCycle P linear).property.2) a

/-- At length zero the bar evaluates to the independently specified cylinder on
the actual exterior coefficient (F 820–826, 843–852). -/
theorem kernelBar_zero (z : C.Obj) (a : D.Obj) (x : (C.Hom z (U.obj a)).V) :
    operations U V linear z (kernelCycle P linear).val 0 a x = (P.app z a).f x := by
  rw [operations_zero]
  exact (P.natural_right z (U.obj a) a (C.id _) x).symm.trans
    (congrArg (P.app z a).f (C.id_compL z (U.obj a) x))

variable (A : NormalizedAdjunction F U) (B : NormalizedAdjunction F V)

include R in
/-- For independently extended chain maps of the geometric cylinder and the
mate, equality of the completed classes is equivalent to the signed identity
test at each object. A positive result gives one primitive, in the product
over *all* string lengths (F 819–826, 849–855, 1539–1545). -/
theorem kernel_end_iff (φ ψ : (EndT).cycles 0)
    (hφ : ∀ a, φ.val 0 a = representerValue P a)
    (hψ : ∀ a, ψ.val 0 a = representerValue (A.changeBand B) a) :
    (EndT).classOf φ = (EndT).classOf ψ ↔ ∀ a,
      let z := (C.Hom (U.obj a) (U.obj a)).cls _ (C.id_closed _)
      (P.app _ a).mapH z = ((A.changeBand B).app _ a).mapH z := by
  constructor
  · intro eqv a
    obtain ⟨H, _, dH⟩ := ((EndT).classOf_eq_iff φ ψ).mp eqv
    have atZero := congrFun (((EndT).D_zero H).symm.trans (congrFun dH 0)) a
    change (C.Hom _ _).d (H 0 a) = φ.val 0 a - ψ.val 0 a at atZero
    exact GComplex.cls_eq_of_sub_eq_d (C.Hom (U.obj a) (V.obj a)) _ _ (H 0 a)
      (atZero.trans (congrArg₂ (· - ·) (hφ a) (hψ a)))
  · intro tests
    apply normalized_classOf_eq_of_project_eq linear R φ ψ
    intro a
    obtain ⟨v, hv⟩ : ∃ v, (C.Hom (U.obj a) (V.obj a)).d v =
        representerValue P a - representerValue (A.changeBand B) a :=
      (Submodule.Quotient.eq _).mp (tests a)
    have killed := (R.retract a a).project.comm_apply v
    rw [hv, map_sub, R.model_d_eq_zero] at killed
    exact (congrArg (R.retract a a).project.f (hφ a)).trans
      ((sub_eq_zero.mp killed).trans (congrArg (R.retract a a).project.f (hψ a)).symm)

end ExoticS4.Strict.NormalizedAdjunction
