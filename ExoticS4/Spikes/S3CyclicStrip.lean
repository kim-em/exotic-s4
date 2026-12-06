module

public import ExoticS4.Lib.Strict.TraceSlideWords
public import ExoticS4.Spikes.AnnularSaddles

/-!
# Three cuts of the marked saddle, cap dot, and reverse saddle

F l.1334–1383, 2564–2574, 2590–2598. The two endpoint labels and both bank
actions are retained in the normalized trace. The local slide primitives
are inputs to the cyclic calculation. The three reduced disk letters are
also available in the actual four-foot matching category of T7.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.S3CyclicStrip

open Strict Strict.Trace DGCat

set_option allowUnsafeReducibility true in
attribute [local reducible] Bimodule.left

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k] {C : DGCat k} {P : Bimodule C C}

section Three

variable (S : DiskSlide P) {I F : C.Obj}
    (s : DiskArrow I F 1) (g : DiskArrow F F 2) (t : DiskArrow F I 1)

/-- Read the closed word immediately before the saddle (F l.2564–2574). -/
def beforeSaddle := S.reading (t.comp (g.comp s))

/-- Read the closed word immediately before the cap dot (F l.2564–2574). -/
def beforeDot := S.reading (s.comp (t.comp g))

/-- Read the closed word immediately before the return saddle (F l.2564–2574). -/
def beforeReturn := S.reading ((g.comp s).comp t)

private theorem reading_reassociate {a b c : C.Obj} {p q r : ℤ}
    (f : DiskArrow a b p) (g : DiskArrow b c q) (h : DiskArrow c a r) :
    S.reading ((h.comp g).comp f) = S.reading (h.comp (g.comp f)) :=
  congrArg (fun x => insertZero P a ((P.right a).actR a a (S.app a) x))
    (C.compL_assoc a b c a f.val g.val h.val)

/-- Removing the saddle from the bar moves the cut past it (F l.2564–2574). -/
theorem saddle_boundary (H : S.Passage s) :
    (complex P).d (H.cut (t.comp g)) = beforeDot S s g t - beforeSaddle S s g t := by
  rw [H.cut_boundary, beforeDot, beforeSaddle, reading_reassociate]

/-- Removing the cap dot from the bar moves the cut past it (F l.2564–2574). -/
theorem dot_boundary (H : S.Passage g) :
    (complex P).d (H.cut (s.comp t)) = beforeReturn S s g t - beforeDot S s g t := by
  rw [H.cut_boundary, beforeReturn, beforeDot, reading_reassociate S g t s,
    reading_reassociate S t s g]

/-- Removing the return saddle closes the cycle of cuts (F l.2564–2574). -/
theorem return_boundary (H : S.Passage t) :
    (complex P).d (H.cut (g.comp s)) = beforeSaddle S s g t - beforeReturn S s g t :=
  H.cut_boundary (g.comp s)

/-- The three cut readings determine the same cohomology class, by the
actual saddle and dot boundaries (F l.2564–2574). -/
theorem three_classes (Hs : S.Passage s) (Hg : S.Passage g) :
    S.readingClass (t.comp (g.comp s)) = S.readingClass (s.comp (t.comp g)) ∧
      S.readingClass (s.comp (t.comp g)) = S.readingClass ((g.comp s).comp t) :=
  ⟨((complex P).cls_eq_of_sub_eq_d (S.reading_closed _) (S.reading_closed _)
      _ (saddle_boundary S s g t Hs)).symm,
    ((complex P).cls_eq_of_sub_eq_d (S.reading_closed _) (S.reading_closed _)
      _ (dot_boundary S s g t Hg)).symm⟩

/-- Independent fusion and successive passage agree up to the specified
two-letter chain homotopy (F l.1355–1361, 2564–2574). -/
theorem compare_fusion (Hs : S.Passage s) (Hg : S.Passage g) (Hgs : S.Passage (g.comp s))
    (Q : (P.obj I F).V) (hQ : (P.obj I F).d Q = Hgs.val - (Hs.pasted Hg).val) :
    (complex P).d (Hs.fusion g t Q) =
      Hgs.cut t - Hs.cut (t.comp g) - Hg.cut (s.comp t) :=
  Hs.fusion_boundary Hg Hgs t Q hQ

/-- Sandwich a mixed return coefficient between the two placed saddles
(F l.1346–1350, 2564–2574). -/
def sandwich (x : (P.obj F I).V) : (P.obj I F).V :=
  (P.left I).actL I F s.val ((P.right I).actR I F x s.val)

private theorem sandwich_defect :
    sandwich s (S.defect t) =
      S.defect (s.comp (t.comp s)) -
        (P.left I).actL F F (s.comp t).val (S.defect s) -
        (P.right F).actR I I (S.defect s) (t.comp s).val := by
  simp only [sandwich, DiskSlide.defect, DiskSlide.returning, DiskArrow.comp, map_sub,
    LinearMap.sub_apply, RightModule.actR_actR]
  have h₁ := P.commute I F I F s.val ((P.left F).actL F I t.val (S.app F)) s.val
  have h₂ := P.commute I I I F s.val (S.app I) (C.compL I F I t.val s.val)
  have h₃ := P.commute I F F F (C.compL F I F s.val t.val) (S.app F) s.val
  erw [h₁, h₂, h₃, (P.left F).actL_actL F I F t.val s.val (S.app F),
    (P.left I).actL_actL I F F s.val (C.compL F I F s.val t.val) (S.app I)]
  rw [C.compL_assoc I F I F s.val t.val s.val]
  abel

private theorem defect_comp_scale
    (h : (s.comp (t.comp s)).val = (2 : k) • (g.comp s).val) :
    S.defect (s.comp (t.comp s)) = (2 : k) • S.defect (g.comp s) := by
  simp only [DiskSlide.defect, DiskSlide.returning, h, map_smul, LinearMap.smul_apply, smul_sub]

/-- Recover the return-saddle primitive by testing the sandwiched defect after
cancelling the exterior braid. The test is multiplication by twice the mixed
circle dot in the fixed strip. Its injectivity is used on the integral model
before specialization (F l.1346–1350, 2564–2574). -/
def recoverReturn (Hs : S.Passage s) (Hgs : S.Passage (g.comp s))
    (h : (s.comp (t.comp s)).val = (2 : k) • (g.comp s).val)
    {E₁ E₂ : GComplex k}
    (r₁ : GComplex.DeformationRetract (P.obj F I) E₁)
    (r₂ : GComplex.DeformationRetract (P.obj I F) E₂)
    (hd : E₂.d = 0) (test : E₁.V →ₗ[k] E₂.V) (htest : Function.Injective test)
    (compare : test (r₁.project.f (S.defect t)) = r₂.project.f (sandwich s (S.defect t))) :
    S.Passage t :=
  S.passageOfRetract t r₁ (by
    apply htest
    rw [map_zero, compare]
    apply (r₂.project_eq_zero_iff hd (by
      rw [sandwich, (P.left I).d_actL, (P.right I).d_actR, s.closed, S.defect_closed]
      simp [LinearMap.zero_apply])).2
    refine ⟨(2 : k) • Hgs.val -
      (P.left I).actL F F (s.comp t).val Hs.val -
      (P.right F).actR I I Hs.val (t.comp s).val, ?_⟩
    rw [sandwich_defect S s t, defect_comp_scale S s g t h, map_sub, map_sub, map_smul,
      Hgs.boundary, (P.left I).d_actL, (P.right F).d_actR,
      (s.comp t).closed, (t.comp s).closed, Hs.boundary]
    simp [(C.Hom F F).sgn_deg 0 _ _ (s.comp t).deg, LinearMap.zero_apply])

/-- If the dot square acts injectively, multiplying by the mixed circle
dot and then by two also acts injectively (F l.1196–1200, 1346–1350). -/
theorem twiceDot_injective {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (z T : A) (hz : z * z = T) (hT : Function.Injective (fun x : M => T • x))
    (h₂ : IsUnit (2 : A)) :
    Function.Injective (fun x : M => ((2 : A) * z) • x) := by
  intro x y hxy
  obtain ⟨u, hu⟩ := h₂
  have he : (u : A) • (z • x) = (u : A) • (z • y) := by simpa [hu, mul_smul] using hxy
  have he' := congrArg (fun m : M => (↑u⁻¹ : A) • m) he
  have hdot : z • x = z • y := by
    simpa only [← mul_smul, ← mul_assoc, Units.inv_mul, one_mul, one_smul] using he'
  apply hT
  simpa only [← mul_smul, hz] using congrArg (fun m : M => z • m) hdot

end Three

section ReducedDisk

open Gl2 Annular AnnularSaddles

variable {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    (pigments : Pigments R) (hT : Transcendental k pigments.teeVal)


/-- The degree-one saddle on the actual reduced four-foot disk (F l.1229–1232). -/
def saddle : DiskArrow (C := matchingDisk hT adjacent) adjacent nested 1 where
  val := (flipLetter pigments hT false).val
  deg := (flipLetter pigments hT false).homogeneous
  closed := rfl

/-- The degree-two marked cap dot on the reduced turnback (F l.1196–1200). -/
def capDot : DiskArrow (C := matchingDisk hT adjacent) nested nested 2 where
  val := (place pigments hT true true 2 (dotFoam pigments true p₀)).val
  deg := (place pigments hT true true 2 (dotFoam pigments true p₀)).homogeneous
  closed := rfl

/-- The return saddle is the reversed marked band (F l.1229–1232). -/
def reverseSaddle : DiskArrow (C := matchingDisk hT adjacent) nested adjacent 1 where
  val := (flipLetter pigments hT true).val
  deg := (flipLetter pigments hT true).homogeneous
  closed := rfl

/-- The class of the closure on the reduced disk can be read using the
diagonal coefficient and straight slide (F l.1370–1371, 2564–2574). -/
def flatSlide : DiskSlide (Bimodule.diagonal (matchingDisk hT adjacent)) where
  app := (matchingDisk hT adjacent).id
  deg := (matchingDisk hT adjacent).id_deg
  closed := (matchingDisk hT adjacent).id_closed

/-- Straight transport on the reduced disk has zero Hom homotopy
(F l.1370–1371, 2564–2574). -/
def flatPassage {a b : Matching 2} {q : ℤ}
    (f : DiskArrow (C := matchingDisk hT adjacent) a b q) : (flatSlide pigments hT).Passage f where
  val := 0
  deg := zero_mem _
  boundary := by
    change 0 = (matchingDisk hT adjacent).compL a a b f.val ((matchingDisk hT adjacent).id a) -
      (matchingDisk hT adjacent).compL a b b ((matchingDisk hT adjacent).id b) f.val
    rw [DGCat.compL_id, DGCat.id_compL, sub_self]

set_option backward.isDefEq.respectTransparency true in
/-- The original cut reads the actual doubly dotted foam on the reduced
disk (F l.1196–1232, 2564–2574). -/
theorem flat_beforeSaddle :
    beforeSaddle (flatSlide pigments hT) (saddle pigments hT) (capDot pigments hT)
      (reverseSaddle pigments hT) =
      insertZero (Bimodule.diagonal (matchingDisk hT adjacent)) adjacent
        (topLetter pigments hT false).val := by
  let C := matchingDisk hT adjacent
  let A : C.Obj := adjacent
  let B : C.Obj := nested
  let s : (C.Hom A B).V := (saddle pigments hT).val
  let g : (C.Hom B B).V := (capDot pigments hT).val
  let t : (C.Hom B A).V := (reverseSaddle pigments hT).val
  have he : C.compL B B A t g = (dottedReverse pigments hT).val :=
    (dottedReverse_val pigments hT).symm
  have hf : C.compL A B A (dottedReverse pigments hT).val s =
      (topLetter pigments hT false).val :=
    congrArg Hochschild.Arrow.val (adjacent_face pigments hT)
  exact congrArg (insertZero (Bimodule.diagonal C) A)
    ((C.id_compL A A _).trans ((C.compL_assoc A B B A s g t).symm.trans
      ((congrArg (fun x => C.compL A B A x s) he).trans hf)))

end ReducedDisk

end ExoticS4.Spikes.S3CyclicStrip
