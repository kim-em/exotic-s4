module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Character
public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Paper.Characters.Trace
public import ExoticS4.Paper.PageEstimate.MarkedHom

/-! # The paired torus denominator of the marked hoop test -/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open DGCat
open scoped TensorProduct

variable {W K : Type} [Field K]

/-- Reflection exchanges the two orientations of the torus insertion. In
the determinant-one coordinates its value is the squared trace
(X l.1836–1854). -/
theorem pairedTorus_reflection (g : (Matrix.SpecialLinearGroup (Fin 2) K)) :
    Characters.SL2.tr g⁻¹ * Characters.SL2.tr (g⁻¹)⁻¹ =
      Characters.SL2.tr g * Characters.SL2.tr g⁻¹ :=
  (congrArg (Characters.SL2.tr g⁻¹ * ·) (congrArg Characters.SL2.tr (inv_inv g))).trans
    (mul_comm _ _)

variable [CharZero K]

/-- The chosen marked torus at constant Laurent order is an allowed ordinary
denominator at the given pin (X l.1844–1854, l.6784–6792, F l.3124–3150). -/
theorem pairedTorus_mem (holonomy : W → (Matrix.SpecialLinearGroup (Fin 2) K)) (w : W)
    (generic : Transcendental ℚ (Characters.SL2.tr (holonomy w) ^ 2)) :
    MvPolynomial.X (w, 0) ∈ SweepAlgebra.oneColorDenominators
      (fun v => Characters.SL2.tr (holonomy v) ^ 2) := by
  simpa only [map_zero, sub_zero] using SweepAlgebra.oneColorShift_mem
    (fun v => Characters.SL2.tr (holonomy v) ^ 2) w 0
    (fun h => generic.ne_zero (h.symm.trans (Rat.cast_zero)))

/-- The inverse is the same fraction on both sides of the vacuum bar, namely
the unit numerator over the marked denominator (X l.6784–6792, l.6833–6839). -/
def pairedTorusInverse (holonomy : W → (Matrix.SpecialLinearGroup (Fin 2) K)) (w : W)
    (generic : Transcendental ℚ (Characters.SL2.tr (holonomy w) ^ 2)) :
    Localization (SweepAlgebra.oneColorDenominators
      (fun v => Characters.SL2.tr (holonomy v) ^ 2)) :=
  IsLocalization.mk' _ 1 ⟨MvPolynomial.X (w, 0), pairedTorus_mem holonomy w generic⟩

/-- The inverse fraction cancels the image of the marked paired torus in
the ordinary slot algebra (X l.1848–1854, l.6784–6792). -/
theorem pairedTorusInverse_mul (holonomy : W → (Matrix.SpecialLinearGroup (Fin 2) K)) (w : W)
    (generic : Transcendental ℚ (Characters.SL2.tr (holonomy w) ^ 2)) :
    let L := Localization (SweepAlgebra.oneColorDenominators
      (fun v => Characters.SL2.tr (holonomy v) ^ 2))
    pairedTorusInverse holonomy w generic * algebraMap (MvPolynomial (W × ℤ) ℚ) L
      (MvPolynomial.X (w, 0)) = 1 := by
  simpa only [pairedTorusInverse, map_one] using
    IsLocalization.mk'_spec (Localization (SweepAlgebra.oneColorDenominators
      (fun v => Characters.SL2.tr (holonomy v) ^ 2))) 1
      ⟨MvPolynomial.X (w, 0), pairedTorus_mem holonomy w generic⟩

variable {k : Type} [Field k] {A : Type} [Ring A] [Algebra k A]
  {R E : DGCat k}

local notation "Slots" => DGCat.ofAlgebra (k := k) A

/-- Transfer a source fraction across a reflected vacuum Hom by an explicit
length-one boundary in the full source bar. The ordinary slot algebra acts
at the vacuum of the dg source (X l.6833–6839, F l.692–701). -/
theorem vacuumFraction_boundary (slot : (Slots).DGFunctor R) (v : R.DGFunctor E)
    (N : R.RightModule) (link : E.Obj) (f : A)
    (m : (N.obj (slot.obj ())).V) (x : (E.Hom link (v.obj (slot.obj ()))).V)
    (hm : (N.obj (slot.obj ())).d m = 0) (hx : (E.Hom link (v.obj (slot.obj ()))).d x = 0) :
    let a := slot.obj ()
    let f' := (slot.map () ()).f f
    (barTensor N (vacuumHom v link)).d (crossingWord N (vacuumHom v link) m f' x) =
      (barPair N (vacuumHom v link) a).f
        (m ⊗ₜ[k] E.compL link (v.obj a) (v.obj a) ((v.map a a).f f') x) -
      (barPair N (vacuumHom v link) a).f (N.actR a a m f' ⊗ₜ[k] x) :=
  crossingWord_boundary N (vacuumHom v link) m ((slot.map () ()).f f) x hm
    (((slot.map () ()).comm_apply f).symm.trans (map_zero (slot.map () ()).f)) hx

/-- A denominator and its inverse act successively as the identity on the
reflected vacuum Hom. Apply this to the images of `t_y` and
`pairedTorusInverse` under the ordinary slot placement
(X l.6784–6792, l.6833–6839). -/
theorem vacuumFraction_inverseAct (slot : (Slots).DGFunctor R) (v : R.DGFunctor E)
    (link : E.Obj) (f g : A) (mul_eq_one : f * g = 1)
    (x : (E.Hom link (v.obj (slot.obj ()))).V) :
    let a := slot.obj ()
    let L := vacuumHom v link
    L.actL a a ((slot.map () ()).f f) (L.actL a a ((slot.map () ()).f g) x) = x := by
  let a := slot.obj ()
  let L := vacuumHom v link
  have hmul : R.compL a a a ((slot.map () ()).f f) ((slot.map () ()).f g) = R.id a :=
    (slot.map_comp () () () g f).symm.trans <|
      (congrArg (slot.map () ()).f
        (show ((Slots).comp () () ()).f (f ⊗ₜ[k] g) = (Slots).id () from mul_eq_one)).trans
        (slot.map_id ())
  exact (L.actL_actL a a a ((slot.map () ()).f g) ((slot.map () ()).f f) x).trans <|
    (congrArg (fun f' => L.actL a a f' x) hmul).trans (L.id_act a x)

end ExoticS4.PageCalculation
