module

public import ExoticS4.Lib.Strict.SlideMoviePrefix

/-!
# Constructing the signed prefix from projected naturality

For the motion maps on the actual generators, the two ways around a slide square
are closed maps. Once their difference projects to zero, the coefficient
contraction gives a single linear movie homotopy on the entire arrow module.
This is the input to the normalized bar extension, F l.1341–1354.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.EndpointBar

open DGCat

variable {k : Type} [CommRing k] {C D : DGCat k} {U V : DGFunctor C D}

/-- The split end model has zero differential because it is supported in
homological degree zero (F l.1334–1345). -/
theorem _root_.ExoticS4.Strict.QTransferData.model_d_eq_zero
    (Q : QTransferData U V) (a b : C.Obj) : (Q.model a b).d = 0 := by
  let A := Q.model a b
  apply A.hom_ext
  intro h q x hx
  by_cases hh : h = 0
  · subst h
    have hd := A.d_deg 0 q x hx
    simpa only [A, zero_add, Q.concentrated a b 1 q one_ne_zero, Submodule.mem_bot,
      LinearMap.zero_apply] using hd
  · have hx0 : x = 0 := by simpa only [A, Q.concentrated a b h q hh, Submodule.mem_bot] using hx
    simp [hx0]

/-- The degree-zero object component of a signed motion movie (F l.1346–1350). -/
structure SignedObjectSlide (U V : DGFunctor C D) where
  /-- The closed arrow read from the signed object movie. -/
  component : ∀ a, (D.Hom (U.obj a) (V.obj a)).V
  degree : ∀ a, component a ∈ (D.Hom (U.obj a) (V.obj a)).deg 0 0
  closed : ∀ a, (D.Hom (U.obj a) (V.obj a)).d (component a) = 0

namespace SignedObjectSlide

variable (s : SignedObjectSlide U V)

/-- First move the disk and then apply the image of the arrow (F l.1351–1354). -/
def moveThenMap (a b : C.Obj) : (C.Hom a b).V →ₗ[k] (D.Hom (U.obj a) (V.obj b)).V :=
  ((D.compL (U.obj a) (V.obj a) (V.obj b)).flip (s.component a)).comp (V.map a b).f

/-- First apply the image of the arrow and then move the disk (F l.1351–1354). -/
def mapThenMove (a b : C.Obj) : (C.Hom a b).V →ₗ[k] (D.Hom (U.obj a) (V.obj b)).V :=
  (D.compL (U.obj a) (U.obj b) (V.obj b) (s.component b)).comp (U.map a b).f

@[simp] theorem moveThenMap_apply (a b : C.Obj) (f : (C.Hom a b).V) :
    s.moveThenMap a b f =
      D.compL (U.obj a) (V.obj a) (V.obj b) ((V.map a b).f f) (s.component a) := rfl

@[simp] theorem mapThenMove_apply (a b : C.Obj) (f : (C.Hom a b).V) :
    s.mapThenMove a b f =
      D.compL (U.obj a) (U.obj b) (V.obj b) (s.component b) ((U.map a b).f f) := rfl

theorem moveThenMap_deg {a b : C.Obj} {q : ℤ} {f : (C.Hom a b).V}
    (hf : f ∈ (C.Hom a b).deg 0 q) : s.moveThenMap a b f ∈ (D.Hom (U.obj a) (V.obj b)).deg 0 q :=
  D.compL_mem _ _ _ ((V.map a b).deg_le 0 q hf) (s.degree a) (zero_add 0) (add_zero q)

theorem mapThenMove_deg {a b : C.Obj} {q : ℤ} {f : (C.Hom a b).V}
    (hf : f ∈ (C.Hom a b).deg 0 q) : s.mapThenMove a b f ∈ (D.Hom (U.obj a) (V.obj b)).deg 0 q :=
  D.compL_mem _ _ _ (s.degree b) ((U.map a b).deg_le 0 q hf) (zero_add 0) (zero_add q)

theorem moveThenMap_closed (hC : C.IsLinear) (a b : C.Obj) (f : (C.Hom a b).V) :
    (D.Hom (U.obj a) (V.obj b)).d (s.moveThenMap a b f) = 0 := by
  simp [DGCat.d_compL, map_closed hC V f, s.closed]

theorem mapThenMove_closed (hC : C.IsLinear) (a b : C.Obj) (f : (C.Hom a b).V) :
    (D.Hom (U.obj a) (V.obj b)).d (s.mapThenMove a b f) = 0 := by
  simp [DGCat.d_compL, map_closed hC U f, s.closed]

/-- F l.1351–1354. Compressed equality on homogeneous arrow readings
suffices to build the signed linear prefix. The contraction is applied to
`V(f) σ - σ U(f)`, including on inhomogeneous sums. -/
def toSignedMoviePrefix (hC : C.IsLinear) (R : QTransferData U V)
    (hproject : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
      (R.retract a b).project.f (s.moveThenMap a b f) =
        (R.retract a b).project.f (s.mapThenMove a b f)) : SignedMoviePrefix U V where
  slide := s.component
  slide_deg := s.degree
  slide_closed := s.closed
  homotopy a b := (R.retract a b).homotopy.comp (s.moveThenMap a b - s.mapThenMove a b)
  homotopy_deg a b q f hf := by
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, zero_sub] using
      (R.retract a b).homotopy_deg (sub_mem (s.moveThenMap_deg hf) (s.mapThenMove_deg hf))
  homotopy_id a := by
    simp [V.map_id, U.map_id, DGCat.id_compL, DGCat.compL_id]
  homotopy_boundary a b f := by
    let defect := s.moveThenMap a b - s.mapThenMove a b
    have hd : (D.Hom (U.obj a) (V.obj b)).d (defect f) = 0 := by
      simp only [defect, LinearMap.sub_apply, map_sub,
        s.moveThenMap_closed hC, s.mapThenMove_closed hC, sub_self]
    have hp : ((C.Hom a b).hPart 0) ≤ LinearMap.ker ((R.retract a b).project.f.comp defect) :=
      iSup_le fun q _ hf => LinearMap.mem_ker.mpr (by
        simpa only [LinearMap.comp_apply, defect, LinearMap.sub_apply, map_sub] using
          (sub_eq_zero.mpr (hproject a b q _ hf)))
    exact (R.retract a b).primitive hd (hp (hC.mem_hPart a b f))

end SignedObjectSlide

/-- Two normalized linear homotopies for the same signed object maps, such as a
placed movie primitive and the Lee-detected contraction, differ by a degree
`(-2,q)` primitive on each homogeneous arrow (F l.1334–1354). -/
theorem SignedMoviePrefix.primitive_oneArrow_difference (Q : QTransferData U V)
    (p p' : SignedMoviePrefix U V) (hobj : ∀ a, p.slide a = p'.slide a)
    {a b : C.Obj} {q : ℤ} {f : (C.Hom a b).V} (hf : f ∈ (C.Hom a b).deg 0 q) :
    ∃ H ∈ (D.Hom (U.obj a) (V.obj b)).deg (-2) q,
      (D.Hom (U.obj a) (V.obj b)).d H = p.homotopy a b f - p'.homotopy a b f := by
  have heq : (D.Hom (U.obj a) (V.obj b)).d (p.homotopy a b f) =
      (D.Hom (U.obj a) (V.obj b)).d (p'.homotopy a b f) := by
    simp only [p.homotopy_boundary, p'.homotopy_boundary, hobj]
  refine ⟨(Q.retract a b).homotopy (p.homotopy a b f - p'.homotopy a b f), ?_⟩
  exact (Q.retract a b).primitive_difference (Q.concentrated a b) (neg_ne_zero.mpr one_ne_zero)
    (p.homotopy_deg a b q f hf) (p'.homotopy_deg a b q f hf) heq

end ExoticS4.Strict.EndpointBar
