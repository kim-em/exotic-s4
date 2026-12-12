module

public import ExoticS4.Lib.Annular.SignedFillingAction
public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidHom

/-!
# Higher homotopies for changes of disk coefficient presentation

F 354–368, 1346–1354. On a string of signed chain maps, one can either
compose two maps in their common foam chart or project to its reduced
model and re-embed between them. The two evaluations are opposite faces of
an interval. For several intermediate charts the product of the specified
contracting homotopies fills the entire cube. The formulas apply before
passing to cycles and permit different source and target complexes.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.ExteriorChart

set_option backward.isDefEq.respectTransparency false

open GComplex
variable {k : Type} [CommRing k] {A B C D : GComplex k} {n : ℕ}

/-- A cubical operator, with its signed boundary and the term on the input
differential (F 354–368). An interval has cochain degree minus one. -/
structure Cell (A B : GComplex k) (n : ℕ) where
  /-- Action on the entire graded coefficient module (F 354–368). -/
  op : A.V →ₗ[k] B.V
  /-- Oriented sum of the face operators (F 354–368). -/
  boundary : A.V →ₗ[k] B.V
  degree : ∀ {h q} {x}, x ∈ A.deg h q → op x ∈ B.deg (h - n) q
  stokes : ∀ x, B.d (op x) = boundary x + ((-1 : ℤ) ^ n) • op (A.d x)

namespace Cell

/-- A single disk matrix is a zero-dimensional coefficient evaluation (F 354–355). -/
def point (f : Hom A B) : Cell A B 0 where
  op := f.f
  boundary := 0
  degree hx := by simpa only [Nat.cast_zero, sub_zero] using f.map_mem_deg hx
  stokes x := by simpa only [pow_zero, one_zsmul, LinearMap.zero_apply, zero_add]
                   using (f.comm_apply x).symm

/-- Apply the next signed operation without a change of chart (F 354–368). -/
def post (t : Cell A B n) (f : Hom B C) : Cell A C n where
  op := f.f ∘ₗ t.op
  boundary := f.f ∘ₗ t.boundary
  degree hx := f.map_mem_deg (t.degree hx)
  stokes x := by simp only [LinearMap.comp_apply, ← f.comm_apply, t.stokes, map_add, map_zsmul]

/-- Re-express the source before evaluating all faces (F 354–368). -/
def pre (t : Cell A B n) (f : Hom C A) : Cell C B n where
  op := t.op ∘ₗ f.f
  boundary := t.boundary ∘ₗ f.f
  degree hx := t.degree (f.map_mem_deg hx)
  stokes x := (t.stokes _).trans (congrArg (fun v => t.boundary (f.f x) +
    ((-1 : ℤ) ^ n) • t.op v) (f.comm_apply x).symm)

/-- Insert a new interval at the latest intermediate chart. The first
two boundary terms glue or split at this aperture. Each earlier face
retains the new homotopy with the opposite sign (F 354–368, 561–576). -/
def interval (t : Cell A B n) (r : DeformationRetract B D) : Cell A B (n + 1) where
  op := r.homotopy ∘ₗ t.op
  boundary := t.op - r.embed.f ∘ₗ r.project.f ∘ₗ t.op - r.homotopy ∘ₗ t.boundary
  degree {h q x} hx := by simpa only [LinearMap.comp_apply, Nat.cast_add_one, sub_add_eq_sub_sub]
                            using r.homotopy_deg (t.degree hx)
  stokes x := by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, pow_succ, mul_neg_one, neg_zsmul]
    rw [eq_sub_of_add_eq (r.contract (t.op x)), t.stokes, map_add, map_zsmul]
    abel

/-- A split at the middle chart is precisely the composite of the separately
transported arrows. The whole interval acts on the input differential as
well (F 354–368, 578–586). -/
theorem compose_homotopy (f : Hom A B) (g : Hom B C) (r : DeformationRetract B D) (x : A.V) :
    let t := ((point f).interval r).post g
    C.d (t.op x) + t.op (A.d x) =
      (g.comp f).f x - ((g.comp r.embed).comp (r.project.comp f)).f x :=
  by simpa only [post, interval, point, LinearMap.comp_apply, ← g.comm_apply, f.comm_apply,
        ← map_add, ← map_sub, Hom.comp] using congrArg g.f (r.contract (f.f x))

end Cell

section Fill

variable {A₀ B₀ : GComplex k} (a : DeformationRetract A A₀) (b : DeformationRetract B B₀)
  (v : A.V →ₗ[k] B.V)

/-- Primitive of a homogeneous coherence obstruction. The two summands
contract the target complement and the source complement respectively.
The sign uses the dimension of the boundary (F 1334–1340, 1372–1383). -/
def filler (n : ℕ) : A.V →ₗ[k] B.V :=
  b.homotopy ∘ₗ v + ((-1 : ℤ) ^ n) •
    (b.embed.f ∘ₗ b.project.f ∘ₗ v ∘ₗ a.homotopy)

/-- Stokes for filling an arbitrary closed boundary of chart operators.
Only its component between the two small models survives (F 1334–1340,
1372–1383). No closure assumption is made on the input. -/
theorem filler_boundary (closed : ∀ x, B.d (v x) = ((-1 : ℤ) ^ n) • v (A.d x)) (x : A.V) :
    B.d (filler a b v n x) + ((-1 : ℤ) ^ n) • filler a b v n (A.d x) =
      v x - b.embed.f (b.project.f (v (a.embed.f (a.project.f x)))) := by
  let ε := (-1 : ℤ) ^ n
  have sign : ε * ε = 1 := (mul_pow (-1 : ℤ) (-1) n).symm.trans (by simp)
  let p := b.embed.f ∘ₗ b.project.f
  have dc (y : B.V) : B.d (p y) = p (B.d y) :=
    ((b.embed.comp b.project).comm_apply y).symm
  change B.d (b.homotopy (v x) + ε • p (v (a.homotopy x))) +
    ε • (b.homotopy (v (A.d x)) + ε • p (v (a.homotopy (A.d x)))) = _
  have ht := b.contract (v x)
  rw [closed, map_zsmul] at ht
  have hs := congrArg (p ∘ₗ v) (a.contract x)
  simp only [LinearMap.comp_apply, map_add, map_sub] at hs
  rw [map_add, map_zsmul, dc, closed, map_zsmul, smul_add, smul_smul, smul_smul,
    sign, one_smul, one_smul]
  change _ + p (v (A.d (a.homotopy x))) +
    (ε • b.homotopy (v (A.d x)) + p (v (a.homotopy (A.d x)))) = _
  rw [eq_sub_of_add_eq ht, eq_sub_of_add_eq hs]
  change _ = v x - p (v (a.embed.f (a.project.f x)))
  dsimp only [ε, p, LinearMap.comp_apply]
  abel

/-- If the small charts are supported in homological degree zero, the
entire obstruction vanishes between them in every negative degree.
Consequently any prescribed coherent boundary there has a specified
higher filler, with no test on the input differential omitted
(F 1334–1340, 1372–1383). -/
theorem fill_negative (pos : 0 < n)
    (src : ∀ h q : ℤ, h ≠ 0 → A₀.deg h q = ⊥)
    (dst : ∀ h q : ℤ, h ≠ 0 → B₀.deg h q = ⊥)
    (degree : ∀ {h q x}, x ∈ A.deg h q → v x ∈ B.deg (h - n) q)
    (closed : ∀ x, B.d (v x) = ((-1 : ℤ) ^ n) • v (A.d x)) :
    (∀ {h q x}, x ∈ A.deg h q → filler a b v n x ∈ B.deg (h - (n + 1 : ℕ)) q) ∧
    ∀ x, B.d (filler a b v n x) + ((-1 : ℤ) ^ n) • filler a b v n (A.d x) = v x := by
  have zero : b.project.f ∘ₗ v ∘ₗ a.embed.f = 0 :=
    A₀.hom_ext fun h q x hx => by
      by_cases hh : h = 0
      · subst h
        exact (Submodule.mem_bot k).mp ((dst _ q (by omega : (0 : ℤ) - n ≠ 0)) ▸
          b.project.map_mem_deg (degree (a.embed.map_mem_deg hx)))
      · have hx0 := (Submodule.mem_bot k).mp ((src h q hh) ▸ hx)
        simp only [hx0, map_zero]
  refine ⟨fun {h q x} hx => ?_, fun x => (filler_boundary a b v closed x).trans ?_⟩
  · change b.homotopy (v x) + ((-1 : ℤ) ^ n) • b.embed.f (b.project.f (v (a.homotopy x))) ∈ _
    have first := b.homotopy_deg (degree hx)
    have second := b.embed.map_mem_deg (b.project.map_mem_deg (degree (a.homotopy_deg hx)))
    rw [show h - (n + 1 : ℕ) = h - n - 1 by omega]
    exact add_mem first (zsmul_mem (by
      simpa only [show h - 1 - n = h - n - 1 by omega] using second) _)
  · have atX : b.project.f (v (a.embed.f (a.project.f x))) = 0 :=
      LinearMap.congr_fun zero (a.project.f x)
    rw [atX, map_zero, sub_zero]

end Fill

open Gl2 Gl2.Tangle CategoryTheory

variable {R U : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)] {P : Pigments R}

/-- The zero-cell supplied by the signed filling evaluator acts on nonclosed
matrices too. The exterior quantum degree is kept in the target (F 578–586). -/
def signedMovie (V : Cx (FoamCat P k U)) {K L : Cx (FoamCat P k U)}
    (j : ℤ) (f : K ⟶ (FoamCat.shiftCx j).obj L) :=
  Cell.point (FoamCat.Reduced.fillingAction V j f)

variable [Fintype U] [DecidableEq U] {a b : Arc P k U} {X Y : Diagram P k U}

/-- A change of coefficient chart built out of actual braid reductions to
the two marked matching ends. Intermediate homotopies at such charts can
be inserted at every position of a cube (F 354–368, 1346–1354). -/
def matchingInterval (hT : Transcendental k P.teeVal)
    (left : BraidReduction X (.flat (MatchingModel.obj P a 0)))
    (right : BraidReduction Y (.flat (MatchingModel.obj P b 0)))
    (t : Cell A (FoamCat.Reduced.homComplex X.complex Y.complex) n) :=
  t.interval (left.matchingHomRetract hT right)

/-- Negative-degree coherence obstructions between actual reduced
disk charts fill after their two endpoint braid reductions to matchings.
For a one-dimensional boundary this compares two specified movie
homotopies by an operator of degree minus two (F 1334–1340, 1372–1383). -/
theorem matching_filler {X' Y' : Diagram P k U} {c d : Arc P k U}
    (hT : Transcendental k P.teeVal)
    (s₁ : BraidReduction X (.flat (MatchingModel.obj P a 0)))
    (s₂ : BraidReduction Y (.flat (MatchingModel.obj P b 0)))
    (t₁ : BraidReduction X' (.flat (MatchingModel.obj P c 0)))
    (t₂ : BraidReduction Y' (.flat (MatchingModel.obj P d 0)))
    (v : (FoamCat.Reduced.homComplex X.complex Y.complex).V →ₗ[k]
      (FoamCat.Reduced.homComplex X'.complex Y'.complex).V)
    (pos : 0 < n)
    (degree : ∀ {h q x}, x ∈ (FoamCat.Reduced.homComplex X.complex Y.complex).deg h q →
      v x ∈ (FoamCat.Reduced.homComplex X'.complex Y'.complex).deg (h - n) q)
    (closed : ∀ x, (FoamCat.Reduced.homComplex X'.complex Y'.complex).d (v x) =
      ((-1 : ℤ) ^ n) • v ((FoamCat.Reduced.homComplex X.complex Y.complex).d x)) :
    let K := filler (s₁.matchingHomRetract hT s₂) (t₁.matchingHomRetract hT t₂) v n
    ∀ x, (FoamCat.Reduced.homComplex X'.complex Y'.complex).d (K x) +
      ((-1 : ℤ) ^ n) • K ((FoamCat.Reduced.homComplex X.complex Y.complex).d x) = v x :=
  (fill_negative _ _ v pos (fun _ _ hh => ite_eq_right hh) (fun _ _ hh => ite_eq_right hh)
    degree closed).2

end ExoticS4.Annular.ExteriorChart
