/- The signed geometric ball marking at a common coefficient place (F l.1547–1575). -/
module

public import ExoticS4.Lib.Gluing.Theory

/-!
# Specializing the signed disk marking

Use the same geometric ball, including its charts, framing and ordered input links,
in both fibers. The hypothesis is a model of the two operations in a common flat local
Hom over the coefficient ring of F §2.5. Its generic reading must detect equality.
The special fiber is read on its own link homology, with arbitrary labels in that fiber.
This formulation leaves the construction of the local models and their geometric readings
as inputs and does not require cohomology to commute with nonflat scalar extension.
-/

@[expose] public section

namespace ExoticS4

open scoped TensorProduct

/-- The coefficient map from `ℤ[1/b₀]` at a field of characteristic `p` allowed by the
disk denominator. For F §2.5, take one even `b₀` for all balls (F l.1547–1559). -/
noncomputable def signedDiskReductionMap (b₀ : ℤ) (p : ℕ) (k : Type)
    [Field k] [CharP k p] (good : ¬(p : ℤ) ∣ b₀) : Localization.Away b₀ →+* k :=
  IsLocalization.Away.lift b₀ (g := Int.castRingHom k)
    (isUnit_iff_ne_zero.mpr (fun h => good ((CharP.intCast_eq_zero_iff k p b₀).mp h)))

/-- The disk coefficient map to a recipient field agrees with the one through the
prime field (M l.580–583, 1648–1650). -/
theorem signedDiskReductionMap_comp {b₀ : ℤ} {p : ℕ} {k k' : Type}
    [Field k] [Field k'] [CharP k p] [CharP k' p] (good : ¬(p : ℤ) ∣ b₀)
    (f : k →+* k') :
    f.comp (signedDiskReductionMap b₀ p k good) = signedDiskReductionMap b₀ p k' good :=
  IsLocalization.ringHom_ext (Submonoid.powers b₀) (Subsingleton.elim _ _)

/-- Local Hom models for the marked ball operations of F l.1294–1302 and 1547–1575.
Both operations refer to one actual geometric ball. The flatness hypothesis is furnished
by the free local Homs in F §2.5, with the paper's uniform choice of coefficient ring. -/
structure IntegralSignedBallOps (A : Type) [CommRing A] where
  /-- The local Hom in which the two geometric readings can be compared. -/
  Hom : (ℓ : FramedLink) → BallFilling (fun _ => Unit) ℓ → Type
  [group : ∀ ℓ B, AddCommGroup (Hom ℓ B)]
  [module : ∀ ℓ B, Module A (Hom ℓ B)]
  [flat : ∀ ℓ B, Module.Flat A (Hom ℓ B)]
  /-- The ordinary evaluation, carried to the disk side of the marking. -/
  ordinary : ∀ ℓ B, Hom ℓ B
  /-- The signed split input and exterior operation. -/
  signed : ∀ ℓ B, Hom ℓ B

attribute [instance] IntegralSignedBallOps.group IntegralSignedBallOps.module
  IntegralSignedBallOps.flat

namespace IntegralSignedBallOps

variable {A K k : Type} [CommRing A] [Field K] [Field k] [Algebra A K] [Algebra A k]
  {T : Gl2DiskTheory k} {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k}

/-- Geometric reading of the extended local Homs, on a specified signed evaluator and
ordinary lasagna theory (F l.1294–1302, 1560–1575). The equations are on all labels of
the given fiber, including the empty tuple for a nullary ball. -/
structure Fiber (I : IntegralSignedBallOps A) (E : DiskBallEvaluator U)
    (L : LasagnaTheory k) (label : ∀ ℓ, L.algebra.H ℓ ≃ₗ[k] E.signed.linkHomology ℓ) where
  /-- Read an extended operation on ordered labels of the actual geometric ball. -/
  read : ∀ ℓ (B : BallFilling (fun _ => Unit) ℓ),
    k ⊗[A] I.Hom ℓ B →ₗ[k] ((∀ i, L.algebra.H (B.link i)) → E.signed.linkHomology ℓ)
  /-- The ordinary operation reads as ordinary lasagna evaluation through the label marking. -/
  read_ordinary : ∀ ℓ (B : BallFilling L.algebra.H ℓ),
    read ℓ B.geometry (1 ⊗ₜ[A] I.ordinary ℓ B.geometry) B.label =
      label ℓ (L.algebra.ev B)
  /-- The signed operation reads as split input states followed by the actual exterior map. -/
  read_signed : ∀ ℓ (B : BallFilling L.algebra.H ℓ),
    read ℓ B.geometry (1 ⊗ₜ[A] I.signed ℓ B.geometry) B.label =
      E.toClosedDiskMovies.op B.geometry (⨂ₜ[k] i, label (B.link i) (B.label i))

variable {I : IntegralSignedBallOps A}
  {T₀ : Gl2DiskTheory K} {U₀ : CoherentDiskAlgebra K T₀} {L₀ : LasagnaTheory K}

/-- The characteristic-zero marking proves equality in each integral local Hom
where its geometric reading is faithful (F l.1560–1567). -/
theorem eq_of_generic_marking [FaithfulSMul A K] (M : SignedBallMarking U₀ L₀)
    (F : I.Fiber M.evaluator L₀ M.label)
    (faithful : ∀ ℓ B, Function.Injective (F.read ℓ B)) (ℓ : FramedLink)
    (B : BallFilling (fun _ => Unit) ℓ) : I.ordinary ℓ B = I.signed ℓ B := by
  apply Module.Flat.tensorProduct_mk_injective A (I.Hom ℓ B) K
  apply faithful ℓ B
  funext v
  let G : BallFilling L₀.algebra.H ℓ := { B with label := v }
  exact (F.read_ordinary ℓ G).trans ((M.ball_eq G).trans (F.read_signed ℓ G).symm)

/-- A single integral equality specializes the geometric marking on every ball over
the chosen coefficient map, including nullary evaluations, cylinders and Koszul
reorderings (F l.1294–1302, 1547–1575 and M l.1637–1650). -/
def Fiber.marking {E : DiskBallEvaluator U}
    {label : ∀ ℓ, L.algebra.H ℓ ≃ₗ[k] E.signed.linkHomology ℓ} (special : I.Fiber E L label)
    (grade : ∀ ℓ h, (L.algebra.grade ℓ h).map (label ℓ).toLinearMap = E.signed.linkGrade ℓ h)
    (eq : ∀ ℓ B, I.ordinary ℓ B = I.signed ℓ B) : SignedBallMarking U L where
  evaluator := E
  label := label
  label_grade := grade
  ball_eq := fun {ℓ} B =>
    (special.read_ordinary ℓ B).symm.trans
      ((congrArg (fun x => special.read ℓ B.geometry (1 ⊗ₜ[A] x) B.label)
        (eq ℓ B.geometry)).trans (special.read_signed ℓ B))

/-- The signed ball comparison on the common residue characteristic of the prime family,
with the specific coefficient map from F §2.5 (M l.567–583, 1637–1650). The same model
and denominator are used before choosing any cutoff. -/
noncomputable def specializeMarkingAtPrime {b₀ : ℤ} {p : ℕ} [CharP k p]
    [Algebra (Localization.Away b₀) K] [FaithfulSMul (Localization.Away b₀) K]
    {J : IntegralSignedBallOps (Localization.Away b₀)} (good : ¬(p : ℤ) ∣ b₀)
    (M : SignedBallMarking U₀ L₀) (generic : J.Fiber M.evaluator L₀ M.label)
    (faithful : ∀ ℓ B, Function.Injective (generic.read ℓ B))
    (E : DiskBallEvaluator U) (label : ∀ ℓ, L.algebra.H ℓ ≃ₗ[k] E.signed.linkHomology ℓ)
    (grade : ∀ ℓ h, (L.algebra.grade ℓ h).map (label ℓ).toLinearMap = E.signed.linkGrade ℓ h)
    (special : letI := (signedDiskReductionMap b₀ p k good).toAlgebra; J.Fiber E L label) :
    SignedBallMarking U L :=
  letI := (signedDiskReductionMap b₀ p k good).toAlgebra
  special.marking grade (eq_of_generic_marking M generic faithful)

end IntegralSignedBallOps

end ExoticS4
