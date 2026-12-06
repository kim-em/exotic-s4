/-
The birth–saddle cancellation movie (F l.1272–1283; Bar-Natan §8.3, Figure 13).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Coefficient
public import ExoticS4.Lib.Gl2.Tangle.Movie.SingleHom
public import ExoticS4.Lib.Gl2.Tangle.Subdivision
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.FourTerm

/-!
# MM11: a cancelling birth and saddle

The two clips are the birth–saddle movie and the stationary subdivision cylinder.
The latter retains the additional uncut arc, since formal diagrams are presentations,
not a quotient by subdivision. Their maps agree exactly over the equivariant foam lattice.

Both time directions are supplied. Blue-oriented geometric templates and a `SimpleLocalHom`
instance remain separate obligations; exact equality here avoids a Hom spanning hypothesis.
No rank-one Hom hypothesis or geometric realization is assumed by the equality below.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.MM11

open CategoryTheory Web

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- The final presentation after creating a circle and merging it with the marked arc. -/
def target (X : FoamCat P k C) (a : X.E) : FoamCat P k C :=
  (X.withCircle (-1)).surgery (some a) none

/-- The stationary cylinder with the same final subdivision as the long clip. -/
def cylinder (X : FoamCat P k C) (a : X.E) : X ⟶ target X a :=
  FoamCat.homMk (X.web.insertMat a) ((IsFoam.insertMat X.web a).of_eq (by
    change (0 : ℤ) = X.shift + (-1) + 1 - X.shift
    omega))

/-- Explicit cancellation of the downward cylinder and its reverse, retaining the exact
shift expression at the long clip's target. -/
def cylinderIso (X : FoamCat P k C) (a : X.E) : X ≅ target X a where
  hom := cylinder X a
  inv := FoamCat.homMk (X.web.insertMat a).transpose
    ((IsFoam.transpose_insertMat X.web a).of_eq (by
      change (0 : ℤ) = X.shift - (X.shift + (-1) + 1)
      omega))
  hom_inv_id := FoamCat.hom_ext (Web.insertMat_mul_transpose X.web a)
  inv_hom_id := FoamCat.hom_ext (Web.transpose_mul_insertMat X.web a)

/-- Cancel the target cylinder in the local-certificate framework. Both reduced endpoints
are the original crossingless complex; the inverse cylinder is an explicit foam matrix. -/
def cancellation (X : FoamCat P k C) (a : X.E) :
    Cx.LocalHomReduction (Diagram.flat X).complex (Diagram.flat (target X a)).complex
      (Diagram.flat X).complex (Diagram.flat X).complex :=
  Cx.LocalHomReduction.ofHEquivs (Cx.HEquiv.refl _)
    (Cx.HEquiv.ofIso (Cx.singleIso (cylinderIso X a).symm 0))

/-- The reverse stationary cylinder, with the original arc presentation at the target. -/
def inverseCylinder (X : FoamCat P k C) (a : X.E) : X.subdivide a ⟶ X :=
  (X.subdivisionIso a).inv

/-- The upward cancellation reduces its subdivided source back to the original complex. -/
def reverseCancellation (X : FoamCat P k C) (a : X.E) :
    Cx.LocalHomReduction (Diagram.flat (X.subdivide a)).complex (Diagram.flat X).complex
      (Diagram.flat X).complex (Diagram.flat X).complex :=
  Cx.LocalHomReduction.ofHEquivs
    (Cx.HEquiv.ofIso (Cx.singleIso (X.subdivisionIso a).symm 0)) (Cx.HEquiv.refl _)

/-- A cylinder between equal successor tables. The matrix stays explicit; equality is
used only to certify that the identity foam has the specified target web. -/
def identify {E : Type} [Fintype E] [DecidableEq E] (W W' : Web C E) (n : ℤ)
    (h : W = W') : (⟨E, W, n⟩ : FoamCat P k C) ⟶ ⟨E, W', n⟩ :=
  FoamCat.homMk W.proj (Eq.rec
    (motive := fun V _ => IsFoam P k W V (n - n) W.proj)
    ((IsFoam.id W).of_eq (sub_self n).symm) h)

/-- A stationary presentation interval. This is the subdivision comparison of the frozen
vocabulary, not a new Morse or Reidemeister event or a supplied arbitrary chain map. -/
inductive Event : {C : Type} → Diagram P k C → Diagram P k C → Type _
  | stationary {C : Type} (X : FoamCat P k C) (a : X.E) :
      Event (.flat X) (.flat (target X a))
  | inverseStationary {C : Type} (X : FoamCat P k C) (a : X.E) :
      Event (.flat (X.subdivide a)) (.flat X)
  | sameWeb {C E : Type} [Fintype E] [DecidableEq E] (W W' : Web C E) (n : ℤ)
      (h : W = W') : Event (.flat ⟨E, W, n⟩) (.flat ⟨E, W', n⟩)

namespace Event

/-- The explicit subdivision cylinder evaluates the stationary presentation interval. -/
def map {D E : Diagram P k C} : Event D E → (D.complex ⟶ E.complex)
  | .stationary X a => Cx.singleMap (cylinder X a) 0
  | .inverseStationary X a => Cx.singleMap (inverseCylinder X a) 0
  | @Event.sameWeb _ _ _ _ _ E' instF instD W W' n h =>
      Cx.singleMap (identify (E := E') W W' n h) 0

end Event

/-- Figure 13, MM11, left clip: a birth followed by the merging saddle. -/
def left (X : FoamCat P k C) (a : X.E) :
    Movie Event (.flat X) (.flat (target X a)) :=
  .then (.morse (.birth X))
    (.morse (.saddle (X.withCircle (-1)) (some a) none (Option.some_ne_none a)))

/-- Figure 13, MM11, right clip: the cylinder, retaining its subdivided arc presentation. -/
def right (X : FoamCat P k C) (a : X.E) :
    Movie Event (.flat X) (.flat (target X a)) :=
  .event (.stationary X a)

/-- Exact MM11 comparison; in particular there is no undetermined sign. -/
theorem map_left_eq_right (X : FoamCat P k C) (a : X.E) :
    (left X a).map Event.map = (right X a).map Event.map := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (i j : Unit) => ?_
  change (∑ (_ : Unit), X.birth ≫ (X.withCircle (-1)).saddle (Option.some_ne_none a)) =
    cylinder X a
  simp only [Fintype.sum_unique]
  exact FoamCat.hom_ext (Web.birth_saddle_eq_insertMat P X.web a)

/-- The stationary clip becomes exactly +identity after cancelling the target cylinder. -/
theorem cancelled_right (X : FoamCat P k C) (a : X.E) :
    (cancellation X a).bend ((right X a).map Event.map) = 𝟙 (Diagram.flat X).complex :=
  (Category.id_comp _).trans (Cx.singleIso (cylinderIso X a) 0).hom_inv_id

/-- The actual birth–saddle clip has the same exact reduced map. This verifies every
entry of the bent map, rather than leaving a scalar to determine by a Hom bound. -/
theorem cancelled_left (X : FoamCat P k C) (a : X.E) :
    (cancellation X a).bend ((left X a).map Event.map) = 𝟙 (Diagram.flat X).complex :=
  (congrArg (cancellation X a).bend (map_left_eq_right X a)).trans (cancelled_right X a)

/-- Figure 13 read upward: split off a circle and then kill it. The middle stationary
interval identifies the successor table after two surgeries with its original table. -/
def reverseLeft (X : FoamCat P k C) (a : X.E) :
    Movie Event (.flat (X.subdivide a)) (.flat X) :=
  .then (.morse (.saddle (X.subdivide a) (some a) none (Option.some_ne_none a)))
    (.then (.event (.sameWeb _ X.web.addCircle (X.shift + 1)
      (Web.surgery_surgery X.web.addCircle (some a) none))) (.morse (.death X)))

/-- The upward stationary clip removes the additional arc presentation. -/
def reverseRight (X : FoamCat P k C) (a : X.E) :
    Movie Event (.flat (X.subdivide a)) (.flat X) :=
  .event (.inverseStationary X a)

/-- The reverse MM11 clips agree exactly, including their scalar. -/
theorem map_reverseLeft_eq_reverseRight (X : FoamCat P k C) (a : X.E) :
    (reverseLeft X a).map Event.map = (reverseRight X a).map Event.map := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun (i j : Unit) => ?_)
  change (∑ (_ : Unit), (X.subdivide a).saddle (Option.some_ne_none a) ≫
    (∑ (_ : Unit), identify _ X.web.addCircle (X.shift + 1)
      (Web.surgery_surgery X.web.addCircle (some a) none) ≫ X.death)) = inverseCylinder X a
  simp only [Fintype.sum_unique]
  apply FoamCat.hom_ext
  change (X.web.subdivide a).saddleMat P (some a) none ⬝
    (((X.web.subdivide a).surgery (some a) none).proj ⬝ X.web.deathMat P) =
      (X.web.insertMat a).transpose
  rw [← Matrix.mul_assoc,
    (Web.supported_saddleMat P (X.web.subdivide a) (some a) none).mul_proj,
    Web.saddle_death_eq_transpose_insertMat]

/-- The upward stationary clip also reduces exactly to +identity. -/
theorem reverseCancelled_right (X : FoamCat P k C) (a : X.E) :
    (reverseCancellation X a).bend ((reverseRight X a).map Event.map) =
      𝟙 (Diagram.flat X).complex :=
  (congrArg (fun φ => (Cx.singleIso (X.subdivisionIso a) 0).hom ≫ φ)
    (Category.comp_id _)).trans (Cx.singleIso (X.subdivisionIso a) 0).hom_inv_id

/-- The actual saddle–death clip has exactly the same reduced map. -/
theorem reverseCancelled_left (X : FoamCat P k C) (a : X.E) :
    (reverseCancellation X a).bend ((reverseLeft X a).map Event.map) =
      𝟙 (Diagram.flat X).complex :=
  (congrArg (reverseCancellation X a).bend (map_reverseLeft_eq_reverseRight X a)).trans
    (reverseCancelled_right X a)

/-- Test the cylinder entry at a state and its unique extension across the inserted arc. -/
def coefficient (X : FoamCat P k C) (a : X.E)
    (φ : (Diagram.flat X).complex ⟶ (Diagram.flat (target X a)).complex)
    (σ : X.E → Bool) : R :=
  (φ.f () ()).val σ (Web.extend (σ a) σ)

/-- The stationary downward clip has coefficient +1 on every admissible state. -/
theorem coefficient_right (X : FoamCat P k C) (a : X.E) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) : coefficient X a ((right X a).map Event.map) σ = 1 :=
  Web.chi_pos ⟨hσ, rfl⟩

/-- The birth–saddle clip has the same coefficient +1, without a sign choice. -/
theorem coefficient_left (X : FoamCat P k C) (a : X.E) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) : coefficient X a ((left X a).map Event.map) σ = 1 :=
  (congrArg (fun φ => coefficient X a φ σ) (map_left_eq_right X a)).trans
    (coefficient_right X a σ hσ)

/-- The reverse cylinder is tested at the same states with source and target exchanged. -/
def reverseCoefficient (X : FoamCat P k C) (a : X.E)
    (φ : (Diagram.flat (X.subdivide a)).complex ⟶ (Diagram.flat X).complex)
    (σ : X.E → Bool) : R :=
  (φ.f () ()).val (Web.extend (σ a) σ) σ

/-- The stationary upward clip also has coefficient +1. -/
theorem reverseCoefficient_right (X : FoamCat P k C) (a : X.E) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) : reverseCoefficient X a ((reverseRight X a).map Event.map) σ = 1 :=
  Web.chi_pos ⟨hσ, rfl⟩

/-- The saddle–death clip has coefficient +1 in the same normalization. -/
theorem reverseCoefficient_left (X : FoamCat P k C) (a : X.E) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) : reverseCoefficient X a ((reverseLeft X a).map Event.map) σ = 1 :=
  (congrArg (fun φ => reverseCoefficient X a φ σ)
    (map_reverseLeft_eq_reverseRight X a)).trans (reverseCoefficient_right X a σ hσ)

/-- Both constant pigment assignments give concrete coefficient-one tests downward. -/
theorem constant_coefficient (X : FoamCat P k C) (a : X.E) (b : Bool) :
    coefficient X a ((left X a).map Event.map) (fun _ => b) = 1 :=
  coefficient_left X a (fun _ => b) (fun _ _ => rfl)

/-- The same two concrete tests fix the upward scalar to +1. -/
theorem constant_reverseCoefficient (X : FoamCat P k C) (a : X.E) (b : Bool) :
    reverseCoefficient X a ((reverseLeft X a).map Event.map) (fun _ => b) = 1 :=
  reverseCoefficient_left X a (fun _ => b) (fun _ _ => rfl)

/-- The displayed downward test really is nonzero when the coefficient ring is nontrivial. -/
theorem coefficient_left_ne_zero [Nontrivial R] (X : FoamCat P k C) (a : X.E)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) :
    coefficient X a ((left X a).map Event.map) σ ≠ 0 :=
  fun h => one_ne_zero ((coefficient_left X a σ hσ).symm.trans h)

/-- The upward coefficient test is nonzero under the same necessary ring hypothesis. -/
theorem reverseCoefficient_left_ne_zero [Nontrivial R] (X : FoamCat P k C) (a : X.E)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) :
    reverseCoefficient X a ((reverseLeft X a).map Event.map) σ ≠ 0 :=
  fun h => one_ne_zero ((reverseCoefficient_left X a σ hσ).symm.trans h)

/-- MM11's downward maps are honestly homotopic, with no projectivization. -/
theorem homotopic (X : FoamCat P k C) (a : X.E) :
    Cx.Homotopic ((left X a).map Event.map) ((right X a).map Event.map) :=
  (cancellation X a).reflect (.of_eq
    ((cancelled_left X a).trans (cancelled_right X a).symm))

/-- MM11 read upward has the same honest homotopy conclusion. -/
theorem reverseHomotopic (X : FoamCat P k C) (a : X.E) :
    Cx.Homotopic ((reverseLeft X a).map Event.map) ((reverseRight X a).map Event.map) :=
  (reverseCancellation X a).reflect (.of_eq
    ((reverseCancelled_left X a).trans (reverseCancelled_right X a).symm))

/-- The downward comparison survives insertion into any presented exterior. -/
theorem inContext {C' : Type} (H : DiagramContext P k C C') (X : FoamCat P k C) (a : X.E) :
    Cx.Homotopic ((Movie.inContext H (left X a)).map Event.map)
      ((Movie.inContext H (right X a)).map Event.map) :=
  H.map_homotopic (homotopic X a)

/-- The upward comparison likewise survives every presented exterior. -/
theorem reverseInContext {C' : Type} (H : DiagramContext P k C C')
    (X : FoamCat P k C) (a : X.E) :
    Cx.Homotopic ((Movie.inContext H (reverseLeft X a)).map Event.map)
      ((Movie.inContext H (reverseRight X a)).map Event.map) :=
  H.map_homotopic (reverseHomotopic X a)

/-- The downward test is invariant under homotopy: these complexes each have one term.
This does not assert that the full local Hom is generated by the stationary cylinder. -/
theorem coefficient_homotopic (X : FoamCat P k C) (a : X.E) (σ : X.E → Bool)
    {φ ψ : (Diagram.flat X).complex ⟶ (Diagram.flat (target X a)).complex}
    (h : Cx.Homotopic φ ψ) : coefficient X a φ σ = coefficient X a ψ σ :=
  congrArg (fun f => coefficient X a f σ) (Cx.single_homotopic_eq h)

/-- The reverse test is invariant under homotopy for the same single-term reason. -/
theorem reverseCoefficient_homotopic (X : FoamCat P k C) (a : X.E) (σ : X.E → Bool)
    {φ ψ : (Diagram.flat (X.subdivide a)).complex ⟶ (Diagram.flat X).complex}
    (h : Cx.Homotopic φ ψ) : reverseCoefficient X a φ σ = reverseCoefficient X a ψ σ :=
  congrArg (fun f => reverseCoefficient X a f σ) (Cx.single_homotopic_eq h)

/-- If a local Hom calculation supplies a scalar comparison, the actual downward
MM11 clip forces that scalar to +1. Faithful scalars are necessary to detect it in R. -/
theorem scalar_one [FaithfulSMul k R] (X : FoamCat P k C) (a : X.E) {c : k}
    (h : Cx.Homotopic ((left X a).map Event.map)
      (Cx.smulMap c ((right X a).map Event.map))) : c = 1 := by
  exact FoamCat.movieCoefficient_scalar_one h () () (fun _ => false)
    (Web.extend false (fun _ => false)) (fun _ => rfl) (fun _ => rfl)
    (coefficient_right X a (fun _ => false) (fun _ _ => rfl))
    (constant_coefficient X a false)

/-- The upward cancellation fixes the scalar independently, with the same faithful
coefficient-ring hypothesis. No appeal to Bar-Natan's up-to-sign MM12/MM13 argument occurs. -/
theorem reverse_scalar_one [FaithfulSMul k R] (X : FoamCat P k C) (a : X.E) {c : k}
    (h : Cx.Homotopic ((reverseLeft X a).map Event.map)
      (Cx.smulMap c ((reverseRight X a).map Event.map))) : c = 1 := by
  exact FoamCat.movieCoefficient_scalar_one h () ()
    (Web.extend false (fun _ => false)) (fun _ => false) (fun _ => rfl) (fun _ => rfl)
    (reverseCoefficient_right X a (fun _ => false) (fun _ _ => rfl))
    (constant_reverseCoefficient X a false)

/-- The actual downward clip has a unique scalar relative to the stationary clip.
This proves existence and uniqueness for this clip, rather than spanning all local maps. -/
theorem existsUnique_scalar [FaithfulSMul k R] (X : FoamCat P k C) (a : X.E) :
    ∃! c : k, Cx.Homotopic ((left X a).map Event.map)
      (Cx.smulMap c ((right X a).map Event.map)) := by
  exact ⟨1, (homotopic X a).trans (.of_eq (Cx.hom_ext
    (funext fun i => funext fun j => (one_smul k (((right X a).map Event.map).f i j)).symm))),
    fun _ h => scalar_one X a h⟩

/-- The upward clip has the same unique, directly computed scalar +1. -/
theorem reverse_existsUnique_scalar [FaithfulSMul k R] (X : FoamCat P k C) (a : X.E) :
    ∃! c : k, Cx.Homotopic ((reverseLeft X a).map Event.map)
      (Cx.smulMap c ((reverseRight X a).map Event.map)) := by
  exact ⟨1, (reverseHomotopic X a).trans (.of_eq (Cx.hom_ext
    (funext fun i => funext fun j =>
      (one_smul k (((reverseRight X a).map Event.map).f i j)).symm))),
    fun _ h => reverse_scalar_one X a h⟩

/-- The downward movie gives a nonzero homotopy class whenever R is nontrivial. -/
theorem not_nullhomotopic [Nontrivial R] (X : FoamCat P k C) (a : X.E) :
    ¬ Cx.Homotopic ((left X a).map Event.map) (Cx.singleMap (0 : X ⟶ target X a) 0) :=
  fun h => one_ne_zero ((constant_coefficient X a false).symm.trans
    (coefficient_homotopic X a (fun _ => false) h))

/-- The reverse movie also gives a nonzero homotopy class. -/
theorem reverse_not_nullhomotopic [Nontrivial R] (X : FoamCat P k C) (a : X.E) :
    ¬ Cx.Homotopic ((reverseLeft X a).map Event.map)
      (Cx.singleMap (0 : X.subdivide a ⟶ X) 0) :=
  fun h => one_ne_zero ((constant_reverseCoefficient X a false).symm.trans
    (reverseCoefficient_homotopic X a (fun _ => false) h))

end ExoticS4.Gl2.Tangle.MovieMove.MM11
