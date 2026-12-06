module

public import ExoticS4.Lib.Annular.IdentityBandGluing
public import ExoticS4.Lib.Strict.TraceConeIdentity

/-!
# Sewing the residue primitive on ordinary identity bands

The strict meridional gluing from the annular heart construction carries the
marked common-disk primitive into the Hom of the two closed identity bands
(F l.263–266, X l.4430–4433).
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.DGBicat

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k] (A : DGBicat k) {p q : A.Conf} {S Q : (A.Cat p q).Obj}

local notation "Δ" => Bimodule.diagonal (A.Cat p q)

/-- The strict ordinary gluing carries the bead cycle to the marked straight
insertion up to the sewn primitive. The two product collars are retained
(X l.1757–1762, 4430–4433). -/
theorem meridionalGluing_residueBead (B : Trace.ResidueBead S Q) :
    (traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q)).d
        ((A.meridionalGluing.map p q).f (Trace.normalize Δ B.rawPrimitive)) =
      (show Trace.Chains (A.identityCoefficient p q) from
        (A.meridionalGluing.map p q).f (Trace.normalize Δ B.rawCycle)) -
        Trace.insertZero (A.identityCoefficient p q) S
          (((A.diagonalToIdentityCoefficient p q).app S S).f ((A.Cat p q).id S)) := by
  have h := B.sew_boundary (Trace.idPushCoefficient Δ)
  rw [Trace.pushHom_id] at h
  change (Trace.complex Δ).d (Trace.normalize Δ B.rawPrimitive) =
    Trace.normalize Δ B.rawCycle - Trace.insertZero Δ S ((A.Cat p q).id S) at h
  refine ((A.meridionalGluing.map p q).comm_apply _).symm.trans ?_
  erw [h, map_sub, A.meridionalGluing_insert_id]

end ExoticS4.Strict.DGBicat
