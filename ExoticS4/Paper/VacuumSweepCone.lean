module

public import ExoticS4.Paper.VacuumJointFractions
public import ExoticS4.Lib.Annular.RepresentedCone

/-! # The signed vacuum denominator before taking fractions

F 3151–3158, X 3161–3170. Order zero of a signed sweep gives a
degree-zero chain on its own face. The cone of its Yoneda map can be
tested at each object, including the empty link. X 3390–3395, 3737–3741
distinguishes the splitting-surface localization from the exterior algebra.
-/

@[expose] public noncomputable section

namespace ExoticS4

variable {k : Type} [Field k]

/-- A degree-zero cocycle, retaining its chain representative (F 3151–3153). -/
abbrev GComplex.ZeroCycle (A : GComplex k) :=
  {x : A.cocycles // x.val ∈ A.deg 0 0}

/-- Place the signed normalized trace chain of order zero on the indicated
face object (F 2467–2480, 3151–3153). -/
def SignedSweepReading.zeroCycle {A : GComplex k} (r : SignedSweepReading A) :
    A.ZeroCycle :=
  ⟨⟨r.place.f (r.cycle 0).val, r.place.map_closed (r.cycle 0).property⟩,
    r.place.map_mem_deg (by simpa using r.cycle_deg 0)⟩

private theorem zeroCycle_cast {A B : GComplex k} (e : A = B) (r : SignedSweepReading A) :
    let z : B.ZeroCycle := e ▸ r.zeroCycle
    B.cls z.val.val z.val.property = cast (congrArg GComplex.H e) (r.coeff 0) := by
  cases e
  rfl

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
  {F : FaceTheory k o cut T} {Y : SweepFaceGeometry F}

/-- The signed chain at the original empty link, identified with the adapted
vacuum by its geometric marking (F 2464–2480, X 3161–3168). -/
def SweepTheory.vacuumZeroCycle (s : SweepTheory k F Y) (g : s.Word) :
    (F.C.Hom F.vacObj F.vacObj).ZeroCycle :=
  Y.vacuumEnd_eq ▸ (s.reading g Y.vacuum Y.vacuumColor).zeroCycle

/-- Its class is the centered vacuum coefficient of this same word
(F 3143–3144, X 3165–3170). -/
theorem SweepTheory.vacuumZeroCycle_class (s : SweepTheory k F Y) (g : s.Word) :
    (F.C.Hom F.vacObj F.vacObj).cls (s.vacuumZeroCycle g).val.val
      (s.vacuumZeroCycle g).val.property = s.vacuumCoeff g 0 :=
  zeroCycle_cast Y.vacuumEnd_eq _

namespace VacuumSewing

variable [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} (S : VacuumSewing G K pin)

local notation "E" => S.eval.face.C.Hom S.eval.face.vacObj S.eval.face.vacObj

/-- Sum the two signed insertions before applying the exterior map. These
are the two readings specified by the sewing's external-word assignment
(F 3151–3153, X 1998–2024). -/
def jointSourceCycle : GComplex.ZeroCycle E :=
  let g := S.sweeps.vacuumZeroCycle (S.extWord 2 pin.jointCuff.2.val)
  let h := S.sweeps.vacuumZeroCycle (S.extWord 2 pin.jointCuffSquare.2.val)
  ⟨g.val + h.val, Submodule.add_mem _ g.property h.property⟩

/-- The exact image of the signed degree-zero source cycle in the exterior
endomorphism complex. This uses only the chain map on the exterior vacuum
(X 3161–3170, 3737–3739). -/
def jointImageCycle : (S.R.Hom S.pt S.pt).ZeroCycle :=
  ⟨⟨S.locEnd.f S.jointSourceCycle.val.val, S.locEnd.map_closed S.jointSourceCycle.val.property⟩,
    S.locEnd.map_mem_deg S.jointSourceCycle.property⟩

/-- The image represents the polynomial class in the two-word test
(F 3151–3153, X 3161–3170). -/
theorem jointImageCycle_class :
    (S.R.Hom S.pt S.pt).cls S.jointImageCycle.val.val S.jointImageCycle.val.property =
      S.vacuumPolynomialClass pin.jointTest :=
  (congrArg S.locEnd.mapH (congrArg₂ (· + ·)
    (S.sweeps.vacuumZeroCycle_class (S.extWord 2 pin.jointCuff.2.val))
    (S.sweeps.vacuumZeroCycle_class (S.extWord 2 pin.jointCuffSquare.2.val)))).trans
      S.jointTest_class.symm

/-- The cone of the Yoneda image of that specific exterior chain. Its value
at any argument is the cone of postcomposition (F 3151–3164). -/
def jointRepresentableCone : S.R.RightModule :=
  DGCat.RightModule.cone (S.R.yonedaArrow S.jointImageCycle.val.val
    S.jointImageCycle.val.property S.jointImageCycle.property)

/-- Evaluation on the vacuum is the actual postcomposition cone of the
signed chain (F 3151–3164). -/
theorem jointRepresentableCone_obj (b : S.R.Obj) :
    S.jointRepresentableCone.obj b = GComplex.cone (S.R.postComp S.jointImageCycle.val.val
      S.jointImageCycle.val.property S.jointImageCycle.property b) := rfl

/-- Only acyclicity at the exterior vacuum remains for this particular
chain. The quotient in X 3390–3395 inverts the page arrows at the splitting
surface. X 3737–3739 gives the exterior its original leg localization. -/
def jointVacuumConeOfAcyclic (h : (S.jointRepresentableCone.obj S.pt).Acyclic) :
    S.JointVacuumCone where
  cycle := S.jointImageCycle.val.val
  closed := S.jointImageCycle.val.property
  degree := S.jointImageCycle.property
  marked := S.jointImageCycle_class
  acyclic := h

end VacuumSewing

end ExoticS4
