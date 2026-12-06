/- Spherical gluing under ball evaluation (Ren–Willis §2.2, Proposition 2.6, F l.1294–1303). -/
module

public import ExoticS4.Lib.Lasagna.Ball
public import ExoticS4.Lib.Movie.SphericalCobordism

/-!
# Spherical gluing for the signed lasagna quotient

A spherical cobordism is a ball filling with one input sphere. Evaluating with
a label on that sphere gives a linear map. Ordered substitution identifies
gluing a filling with evaluating it first and then applying this map.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

variable {source target : FramedLink} (S : SphericalCobordism source target)

/-- Every input of a spherical cobordism has the incoming link. -/
theorem link_eq_source (i : Fin S.filling.n) : S.filling.link i = source := by
  exact (congrArg S.filling.link (Fin.ext (by have := S.one; omega))).trans S.input

/-- Put a label on the incoming sphere of the spherical cobordism. -/
def labelled {H : FramedLink → Type} (v : H source) : BallFilling H target where
  n := S.filling.n
  chart := S.filling.chart
  link := fun _ => source
  label := fun _ => v
  surface := S.filling.surface
  isBallChart := S.filling.isBallChart
  disjoint := S.filling.disjoint
  isFramedSurface := S.filling.isFramedSurface
  collar i := by simpa only [S.link_eq_source i] using S.filling.collar i
  end_eq := S.filling.end_eq

/-- The incoming sphere is the sole input of the labelled shell. -/
def inputIndex : Fin S.filling.n := ⟨0, by have := S.one; omega⟩

@[simp] theorem labelled_updateLabel {H : FramedLink → Type} (v w : H source) :
    (S.labelled v).updateLabel S.inputIndex w = S.labelled w := by
  simp only [labelled, Filling.updateLabel]
  congr 1
  funext j
  rw [show j = S.inputIndex from Fin.ext (by have := S.one; change j.val = 0; omega)]
  exact Function.update_self S.inputIndex w (fun _ => v)

variable {k : Type} [CommRing k] (A : LasagnaAlgebra k)

/-- The quotient class of the labelled shell is linear in its sole label. -/
def labelledClass : A.H source →ₗ[k] Skein A E4 stdOrientation target.toSurfaceData where
  toFun v := Skein.mk (S.labelled v)
  map_add' v w := by
    rw [← S.labelled_updateLabel v (v + w), ← S.labelled_updateLabel v w]
    exact (Skein.mk_updateLabel_add (A := A) (S.labelled v) S.inputIndex v w).trans
      (congrArg (fun F => Skein.mk (A := A) F +
        Skein.mk ((S.labelled v).updateLabel S.inputIndex w)) (S.labelled_updateLabel v v))
  map_smul' a v := by
    rw [← S.labelled_updateLabel v (a • v)]
    exact (Skein.mk_updateLabel_smul (A := A) (S.labelled v) S.inputIndex a v).trans
      (congrArg (fun F => a • Skein.mk (A := A) F) (S.labelled_updateLabel v v))

/-- The cobordism map induced by evaluation of the one-input shell. -/
def eval : A.H source →ₗ[k] A.H target :=
  (Skein.ballEval A target).comp (S.labelledClass A)

@[simp] theorem eval_apply (v : A.H source) : S.eval A v = A.ev (S.labelled v) :=
  Skein.ballEval_mk _

/-- Glue the shell to the input skein class, represented by its radial label.
`glue_mk_of_substitution` identifies this map with geometric grafting. -/
def glue : Skein A E4 stdOrientation source.toSurfaceData →ₗ[k]
    Skein A E4 stdOrientation target.toSurfaceData :=
  (S.labelledClass A).comp (Skein.ballEval A source)

/-- Grafting with a changed input enumeration transports the Koszul sign of
the graft to the outgoing skein class (F l.207–210). -/
theorem glue_mk_of_signedSubstitution (G : BallFilling A.H source) (G' : BallFilling A.H target)
    {ε : ℤˣ} (hG : G.IsInUnitBall)
    (h : (S.labelled (A.ev G)).SignedSubst A.grade S.inputIndex G G' ε) :
    S.glue A (Skein.mk G) = ((ε : ℤ) : k) • Skein.mk G' := by
  simpa only [glue, labelledClass, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Skein.ballEval_mk] using Skein.mk_eq_of_signedSubst (A := A) hG h rfl

/-- Grafting an actual filling in order gives the class produced by shell gluing
(Ren–Willis Proposition 2.6, arXiv:2402.10452v3 l.357–367). -/
theorem glue_mk_of_substitution (G : BallFilling A.H source) (G' : BallFilling A.H target)
    (hG : G.IsInUnitBall)
    (h : (S.labelled (A.ev G)).IsOrderedSubst S.inputIndex G G') :
    S.glue A (Skein.mk G) = Skein.mk G' := by
  simpa using S.glue_mk_of_signedSubstitution A G G' hG (.ordered h)

/-- The 4-ball equivalences intertwine gluing with the evaluated cobordism map
(Ren–Willis Proposition 2.6, arXiv:2402.10452v3 l.362–367). -/
theorem ballEquiv_glue (x : Skein A E4 stdOrientation source.toSurfaceData) :
    Skein.ballEquiv A target (S.glue A x) = S.eval A (Skein.ballEquiv A source x) :=
  rfl

end ExoticS4.Movie.SphericalCobordism
