module

public import ExoticS4.Lib.Gluing.CollarPathCategory
public import ExoticS4.Lib.Gluing.MarkedDiskTurn

/-!
# Disk turns along a jointly placed framed path

In the linear path model, joint placement takes a collar path and a free
disk input. At the two ends its signed cylinder is natural in the free input.
This constructs the dg turn by restriction and transports the reflection
square from the original chart (F 817–826, 1515–1545). To use this model
geometrically the joint action must evaluate the given movies on disk Homs.
-/

@[expose] public noncomputable section

namespace ExoticS4.CoherentDiskAlgebra

open DGCat ReturningCollar

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {C D : DGCat k} {F G : DGFunctor C D}

/-- Conjugation on the full graded cohomology, using the actual forward
cylinder at both ends. Both leg maps are quasi-isomorphisms by the inverse
cylinder homotopies (F 822–826, 1539–1545). -/
def cylinderHom (e : F.NatQuasiIso G) (a b : C.Obj) :
    (D.Hom (F.obj a) (F.obj b)).H ≃ₗ[k] (D.Hom (G.obj a) (G.obj b)).H :=
  (LinearEquiv.ofBijective ((e.yonedaPost a).app b).mapH
    (D.postComp_quasiIso (e.η_closed b) (e.η_deg b) (e.θ_closed b) (e.θ_deg b) (e.θ_η b)
      (e.η_θ b) (F.obj a))).trans
  (LinearEquiv.ofBijective ((e.yonedaPre a).app b).mapH
    (D.preComp_quasiIso (e.η_closed a) (e.η_deg a) (e.θ_closed a) (e.θ_deg a) (e.θ_η a)
      (e.η_θ a) (G.obj b))).symm

/-- Transporting the old action on a class gives the new action, with both
input ends free (F 820–826). -/
theorem cylinderHom_map (e : F.NatQuasiIso G) (a b : C.Obj) (z : (C.Hom a b).H) :
    cylinderHom e a b ((F.map a b).mapH z) = (G.map a b).mapH z := by
  let pre := LinearEquiv.ofBijective ((e.yonedaPre a).app b).mapH
    (D.preComp_quasiIso (e.η_closed a) (e.η_deg a) (e.θ_closed a) (e.θ_deg a) (e.θ_η a)
      (e.η_θ a) (G.obj b))
  change pre.symm (((e.yonedaPost a).app b).mapH ((F.map a b).mapH z)) = _
  apply pre.symm_apply_eq.mpr
  change ((e.yonedaPost a).app b).mapH ((F.map a b).mapH z) =
    ((e.yonedaPre a).app b).mapH ((G.map a b).mapH z)
  exact (GComplex.Hom.mapH_comp ((e.yonedaPost a).app b) (F.map a b) z).symm.trans
    ((GComplex.Hom.mapH_congr (φ := ((e.yonedaPost a).app b).comp (F.map a b))
      (ψ := ((e.yonedaPre a).app b).comp (G.map a b)) (e.natural a b) z).trans
        (GComplex.Hom.mapH_comp _ _ z))

variable {T : Gl2DiskTheory k} {m : ℕ} {U V : DGFunctor (T.disk m) (T.disk m)}

/-- Transport a reflected matching calculation along the same cylinder at
each of its four ends. The old comparison can be supplied independently
(F 1515–1538, 1543–1545). -/
def carryReflection (e : U.NatQuasiIso V) (r : ReflectedMatchingReadings T U) :
    ReflectedMatchingReadings T V where
  reflect := r.reflect
  matching := r.matching
  before := r.before
  afterTurn a y := (((cylinderHom e (T.web a) y).symm.trans (r.afterTurn a y)).trans
    (cylinderHom e (r.reflect y) (T.web (r.matching a))))
  square a y z := by
    simp only [LinearEquiv.trans_apply, ← cylinderHom_map e, LinearEquiv.symm_apply_apply, r.square]

/-- Restrict the joint disk placement at the final mark. A path from a
quasi-fully faithful product chart supplies the entire proof on arbitrary
perfect objects (F 817–826, 1539–1545). -/
def ofPlacedPath {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
    (J : ∀ n, DGFunctor ((pathCategory k (X n)).tensor (T.disk n)) (T.disk n))
    {p q : ∀ n, X n} (route : ∀ n, Path (p n) (q n))
    (product : ∀ n, (atMark (J n) ⟨p n⟩).IsQuasiFullyFaithful) : CoherentDiskAlgebra k T where
  turn n := atMark (J n) ⟨q n⟩
  turn_ff n a b := by
    let e := ofMarkedIso (J n) (pathIso (basisReading k (X n)) (route n))
      (basisCycle k (FundamentalGroupoid.fromPath (.mk (route n)))) rfl
    change Function.Bijective ((atMark (J n) ⟨q n⟩).map a b).mapH
    exact (funext (cylinderHom_map e a b)) ▸ (cylinderHom e a b).bijective.comp (product n a b)

end ExoticS4.CoherentDiskAlgebra
