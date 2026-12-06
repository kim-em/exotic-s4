/-
Relative and (twisted) cyclic seam Hom complexes.
Route S K.9; F l.254–266, 277–278; X l.5857–5864.
-/
module

public import ExoticS4.Lib.Strict.DGBicat

/-! # Hom complexes for strict gluing

The two-sided bar models equation (1.1). The normalized cyclic bar models a
self-gluing, with the twist acting on the covariant coefficient variable.
A transverse arrow enters at bar length zero.
-/

@[expose] public section
noncomputable section

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Objects of the relative gluing have one shared seam configuration (F l.255–256). -/
abbrev RelTensorObj (R : A.RightFamily) (L : A.LeftFamily) :=
  Σ p : A.Conf, (R.Cat p).Obj × (L.Cat p).Obj

/-- The Hom of equation (1.1), realized as a direct-sum two-sided bar (F l.254–261). -/
def relTensorHom (R : A.RightFamily) (L : A.LeftFamily) (x y : RelTensorObj R L) : GComplex k :=
  barTensor (R.homModule x.2.1 y.2.1) (L.homModule x.2.2 y.2.2)

/-- The length-zero chain map for an arrow cut at an actual seam band (F l.265, 277–278). -/
def relTensorInsert (R : A.RightFamily) (L : A.LeftFamily) (x y : RelTensorObj R L)
    (a : (A.Cat x.1 y.1).Obj) :
    GComplex.Hom
      (((R.homModule x.2.1 y.2.1).obj a).tensor ((L.homModule x.2.2 y.2.2).obj a))
      (relTensorHom R L x y) :=
  barPair (R.homModule x.2.1 y.2.1) (L.homModule x.2.2 y.2.2) a

/-- The length-zero identity candidate at the unit seam band (F l.569–572). -/
def relTensorUnit (R : A.RightFamily) (L : A.LeftFamily) (x : RelTensorObj R L) :
    (relTensorHom R L x x).V :=
  (relTensorInsert R L x x (A.idObj x.1)).f
    (((R.Cat x.1).castHom (R.act_id x.2.1).symm rfl).f ((R.Cat x.1).id x.2.1) ⊗ₜ[k]
      ((L.Cat x.1).castHom rfl (L.id_act x.2.2).symm).f ((L.Cat x.1).id x.2.2))

/-- The length-zero identity candidate is homogeneous of bidegree `(0, 0)` (F l.569–572). -/
theorem relTensorUnit_mem (R : A.RightFamily) (L : A.LeftFamily) (x : RelTensorObj R L) :
    relTensorUnit R L x ∈ (relTensorHom R L x x).deg 0 0 :=
  (relTensorInsert R L x x (A.idObj x.1)).deg_le 0 0
    (GComplex.tmul_mem_tensorDeg _ _
      (((R.Cat x.1).castHom (R.act_id x.2.1).symm rfl).deg_le 0 0 ((R.Cat x.1).id_deg x.2.1))
      (((L.Cat x.1).castHom rfl (L.id_act x.2.2).symm).deg_le 0 0 ((L.Cat x.1).id_deg x.2.2))
      (add_zero 0) (add_zero 0))

/-- The seam identification required to form Hom complexes for a twisted self-gluing
(X l.5857–5864). A strict automorphism supplies these functors on band categories. -/
structure SeamTwist (A : DGBicat k) where
  /-- Transport of the boundary-point configurations. -/
  conf : A.Conf → A.Conf
  /-- Transport of bands and band morphisms. -/
  map : ∀ p q, DGFunctor (A.Cat p q) (A.Cat (conf p) (conf q))

/-- The identity identification of the two seam copies. -/
def SeamTwist.identity (A : DGBicat k) : SeamTwist A where
  conf := id
  map p q := DGFunctor.id (A.Cat p q)

/-- Cut pieces for a twisted self-gluing, with the left seam matched by the twist
(X l.5857–5864). -/
abbrev TwistedTraceObj (M : A.BimoduleFamily) (T : SeamTwist A) :=
  Σ p : A.Conf, (M.Cat (T.conf p) p).Obj

/-- Coefficient of the twisted trace with fibre `Hom(m · a, T b · n)`
(F l.263–264; X l.5857–5864). -/
def twistedTraceCoefficient (M : A.BimoduleFamily) (T : SeamTwist A)
    (m n : TwistedTraceObj M T) : Bimodule (A.Cat m.1 n.1) (A.Cat m.1 n.1) :=
  (M.homBimoduleBetween m.2 n.2).restrictTarget (T.map m.1 n.1)

/-- The coefficient uses the actual transported band on the left of the target piece
(X l.5857–5864). -/
theorem twistedTraceCoefficient_obj (M : A.BimoduleFamily) (T : SeamTwist A)
    (m n : TwistedTraceObj M T) (a b : (A.Cat m.1 n.1).Obj) :
    (twistedTraceCoefficient M T m n).obj a b =
      (M.Cat (T.conf m.1) n.1).Hom
        ((M.actR (T.conf m.1) m.1 n.1).obj (m.2, a))
        ((M.actL (T.conf m.1) (T.conf n.1) n.1).obj ((T.map m.1 n.1).obj b, n.2)) := rfl

/-- The ordinary normalized cyclic Hom for a self-gluing (F l.263–266). -/
def traceHom (M : A.BimoduleFamily) (m n : Σ p : A.Conf, (M.Cat p p).Obj) : GComplex k :=
  Trace.complex (M.homBimodule m.2 n.2)

/-- The normalized cyclic Hom for a twisted self-gluing (X l.5857–5864). -/
def twistedTraceHom (M : A.BimoduleFamily) (T : SeamTwist A)
    (m n : TwistedTraceObj M T) : GComplex k :=
  Trace.complex (twistedTraceCoefficient M T m n)

/-- Insertion of an actual cut arrow into the ordinary trace at bar length zero (F l.265). -/
def traceInsert (M : A.BimoduleFamily) (m n : Σ p : A.Conf, (M.Cat p p).Obj)
    (a : (A.Cat m.1 n.1).Obj) :
    GComplex.Hom ((M.homBimodule m.2 n.2).obj a a) (traceHom M m n) :=
  Trace.insertZeroHom _ a

/-- Insertion of an actual cut arrow into the twisted trace at bar length zero (X l.5857–5864). -/
def twistedTraceInsert (M : A.BimoduleFamily) (T : SeamTwist A)
    (m n : TwistedTraceObj M T) (a : (A.Cat m.1 n.1).Obj) :
    GComplex.Hom ((twistedTraceCoefficient M T m n).obj a a) (twistedTraceHom M T m n) :=
  Trace.insertZeroHom _ a

end ExoticS4.Strict.DGBicat
