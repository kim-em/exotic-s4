module

public import ExoticS4.Lib.Gluing.MarkedCylinderHom
public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# Marked Homs across independently cut pages

Two collared seams can read the same lifted face link with different seam
profiles and banks. Their full relative Homs compare via the common face Hom.
The maps keep the marked endpoints, composition, and both degrees
(F l.254–266, 2704–2717, 2770–2772).
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedExcision

open DGCat Strict
open scoped TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
  {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}

/-- A geometric reading of the specified lifted face link in one chosen
product collar (F l.254–262, 2704–2717). -/
structure PageReading (E : MarkedExcision F C) (t : F.Link) where
  /-- The actual lifted seam profile. -/
  profile : E.bands.Conf
  /-- The tangle on the negative bank. -/
  negative : S.PieceTangle .neg (E.profile profile)
  /-- The tangle on the positive bank. -/
  positive : S.PieceTangle .pos (E.profile profile)
  /-- The pieces read the specified tangle with its full lift. -/
  reads : C.Reading t (E.profile profile) negative positive

namespace PageReading

variable {s t u : F.Link}

/-- The relative object selected by the marked banks (F l.254–262). -/
abbrev obj (a : PageReading E s) : (E.bands.relTensor E.negative E.positive).Obj :=
  E.readingObj a.profile a.negative a.positive

/-- The bar Hom of the chosen readings of the two lifted links
(F l.254–266, 2712–2717). -/
abbrev hom (a : PageReading E s) (b : PageReading E t) : GComplex k :=
  (E.bands.relTensor E.negative E.positive).Hom a.obj b.obj

/-- The comparison out of the full signed bar, with its endpoints identified
with the actual lifted face links (F l.254–266, 2712–2717). -/
def toFace (a : PageReading E s) (b : PageReading E t) :
    GComplex.Hom (a.hom b) (F.C.Hom (F.obj s) (F.obj t)) :=
  (F.C.castHom (E.compare_obj s _ _ _ a.reads) (E.compare_obj t _ _ _ b.reads)).comp
    (E.compare.map a.obj b.obj)

/-- Marking the endpoints preserves the quasi-isomorphism of the full relative
Hom with the face Hom (F l.254–266). -/
theorem toFace_quasiIso (a : PageReading E s) (b : PageReading E t) :
    (a.toFace b).QuasiIso := by
  let cast := F.C.castHom (E.compare_obj s _ _ _ a.reads) (E.compare_obj t _ _ _ b.reads)
  have cast_bijective {a₀ a₁ b₀ b₁ : F.C.Obj} (ha : a₀ = a₁) (hb : b₀ = b₁) :
      Function.Bijective (F.C.castHom ha hb).f := by
    subst a₁
    subst b₁
    exact Function.bijective_id
  have hcast := cast.quasiIso_of_bijective (cast_bijective _ _)
  have hcomp : (a.toFace b).mapH =
      cast.mapH ∘ₗ (E.compare.map a.obj b.obj).mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp cast (E.compare.map a.obj b.obj) ξ
  exact (hcomp.symm ▸ hcast.comp (E.compare_ff a.obj b.obj) :
    Function.Bijective (a.toFace b).mapH)

/-- The two bank coefficients at a specified lifted band (F l.254–262). -/
abbrev bandCoefficients (a : PageReading E s) (b : PageReading E t)
    (band : C.BandTangle (E.profile a.profile) (E.profile b.profile)) : GComplex k :=
  let A := E.bandObj _ _ band
  ((E.negative.homModule a.obj.2.1 b.obj.2.1).obj A).tensor
    ((E.positive.homModule a.obj.2.2 b.obj.2.2).obj A)

/-- Insert the coefficients at their marked band in bar length zero (F l.254–266). -/
def insertBand (a : PageReading E s) (b : PageReading E t)
    (band : C.BandTangle (E.profile a.profile) (E.profile b.profile)) :
    GComplex.Hom (a.bandCoefficients b band) (a.hom b) :=
  E.bands.relTensorInsert E.negative E.positive a.obj b.obj (E.bandObj _ _ band)

/-- On the length-zero summand the comparison uses the two actual bank maps
and their common lifted band (F l.254–266, 2770–2772). -/
theorem toFace_insert (a : PageReading E s) (b : PageReading E t)
    (band : C.BandTangle (E.profile a.profile) (E.profile b.profile)) :
    (a.toFace b).comp (a.insertBand b band) = E.insertAtEnds a.reads b.reads band := rfl

/-- Composition is preserved on the entire bar, with all three endpoints
marked in the face (F l.254–266, 2748–2754). -/
theorem toFace_comp (a : PageReading E s) (b : PageReading E t) (c : PageReading E u)
    (g : (b.hom c).V) (f : (a.hom b).V) :
    (a.toFace c).f
        (((E.bands.relTensor E.negative E.positive).comp a.obj b.obj c.obj).f (g ⊗ₜ[k] f)) =
      (F.C.comp (F.obj s) (F.obj t) (F.obj u)).f
        ((b.toFace c).f g ⊗ₜ[k] (a.toFace b).f f) := by
  exact (congrArg (F.C.castHom (E.compare_obj s _ _ _ a.reads)
    (E.compare_obj u _ _ _ c.reads)).f (E.compare.map_comp a.obj b.obj c.obj f g)).trans
    (F.C.castHom_comp_f (E.compare_obj s _ _ _ a.reads)
      (E.compare_obj t _ _ _ b.reads) (E.compare_obj u _ _ _ c.reads) _ _)

/-- The comparison on the bigraded cohomology of a marked Hom
(F l.254–266, 2712–2717). -/
def toFaceH (a : PageReading E s) (b : PageReading E t) :
    (a.hom b).H ≃ₗ[k] (F.C.Hom (F.obj s) (F.obj t)).H :=
  LinearEquiv.ofBijective (a.toFace b).mapH (a.toFace_quasiIso b)

/-- The cohomology class of a length-zero insertion has the marked band
reading in the common face (F l.254–266, 2770–2772). -/
theorem toFaceH_insert (a : PageReading E s) (b : PageReading E t)
    (band : C.BandTangle (E.profile a.profile) (E.profile b.profile))
    (x : (a.bandCoefficients b band).H) :
    a.toFaceH b ((a.insertBand b band).mapH x) = (E.insertAtEnds a.reads b.reads band).mapH x :=
  ((a.toFace b).mapH_comp (a.insertBand b band) x).symm.trans
    (congrArg (fun m => m.mapH x) (a.toFace_insert b band))

/-- Marked composition on cohomology includes precomposition and
postcomposition by either of the two closed end arrows (F l.2748–2754). -/
theorem toFaceH_comp (a : PageReading E s) (b : PageReading E t) (c : PageReading E u)
    (g : (b.hom c).H) (f : (a.hom b).H) :
    a.toFaceH c
        (((E.bands.relTensor E.negative E.positive).cohomologyCategory.comp
          a.obj b.obj c.obj).f (g ⊗ₜ[k] f)) =
      (F.C.cohomologyCategory.comp (F.obj s) (F.obj t) (F.obj u)).f
        (b.toFaceH c g ⊗ₜ[k] a.toFaceH b f) := by
  obtain ⟨g, hg, rfl⟩ := GComplex.exists_cls g
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls f
  change (a.toFace c).mapH (((E.bands.relTensor E.negative E.positive).comp
    a.obj b.obj c.obj).cohomologyTensor.f (_ ⊗ₜ[k] _)) =
      (F.C.comp _ _ _).cohomologyTensor.f
        ((b.toFace c).mapH ((b.hom c).cls g hg) ⊗ₜ[k]
          (a.toFace b).mapH ((a.hom b).cls f hf))
  rw [GComplex.Hom.cohomologyTensor_cls _ hg hf, GComplex.Hom.mapH_cls,
    GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.cohomologyTensor_cls]
  exact GComplex.cls_congr _ _ _ (a.toFace_comp b c g f)

variable {S' : cut.Seam} {C' : S'.ProductCollar} {E' : MarkedExcision F C'}

/-- Compare marked Homs on independently cut pages at the very same lifted
endpoints. Each excision retains its own seams, band categories, and profiles
(F l.2704–2717). -/
def compareH (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t) :
    (a.hom b).H ≃ₗ[k] (a'.hom b').H :=
  (a.toFaceH b).trans (a'.toFaceH b').symm

/-- A class is carried to the class with the same marked face reading
(F l.2704–2717). -/
theorem compareH_eq_iff (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t) (f : (a.hom b).H) (f' : (a'.hom b').H) :
    a.compareH b a' b' f = f' ↔ a.toFaceH b f = a'.toFaceH b' f' :=
  (a'.toFaceH b').symm_apply_eq

/-- Insertions from distinct bands correspond exactly when their marked
coefficients have equal readings in the lifted face (F l.2712–2717, 2770–2772). -/
theorem compareH_insert_iff (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t)
    (band : C.BandTangle (E.profile a.profile) (E.profile b.profile))
    (band' : C'.BandTangle (E'.profile a'.profile) (E'.profile b'.profile))
    (x : (a.bandCoefficients b band).H) (x' : (a'.bandCoefficients b' band').H) :
    a.compareH b a' b' ((a.insertBand b band).mapH x) = (a'.insertBand b' band').mapH x' ↔
      (E.insertAtEnds a.reads b.reads band).mapH x =
        (E'.insertAtEnds a'.reads b'.reads band').mapH x' := by
  rw [compareH_eq_iff, toFaceH_insert, toFaceH_insert]

/-- Comparing the cut readings commutes with the projection to each
bidegree (F l.254–266, 2704–2717). -/
theorem compareH_HProj (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t) (p : ℤ × ℤ) (f : (a.hom b).H) :
    a.compareH b a' b' ((a.hom b).HProj p f) =
      (a'.hom b').HProj p (a.compareH b a' b' f) := by
  rw [compareH_eq_iff]
  change (a.toFace b).mapH ((a.hom b).HProj p f) =
    (a'.toFace b').mapH ((a'.hom b').HProj p (a.compareH b a' b' f))
  rw [GComplex.Hom.mapH_HProj, GComplex.Hom.mapH_HProj]
  exact congrArg ((F.C.Hom (F.obj s) (F.obj t)).HProj p)
    ((a.compareH_eq_iff b a' b' f _).mp rfl)

/-- Three independent cut readings compare transitively through the same
lifted face Hom (F l.2712–2717). -/
theorem compareH_trans {S'' : cut.Seam} {C'' : S''.ProductCollar} {E'' : MarkedExcision F C''}
    (a : PageReading E s) (b : PageReading E t) (a' : PageReading E' s) (b' : PageReading E' t)
    (a'' : PageReading E'' s) (b'' : PageReading E'' t) (f : (a.hom b).H) :
    a'.compareH b' a'' b'' (a.compareH b a' b' f) = a.compareH b a'' b'' f := by
  simp only [compareH, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- Marked composition transports across independent cuts. In particular, the
left and right end actions transport once their band coefficients give the
same classes in the common lifted face (F l.2712–2717, 2770–2772). -/
theorem compareH_comp (a : PageReading E s) (b : PageReading E t) (c : PageReading E u)
    (a' : PageReading E' s) (b' : PageReading E' t) (c' : PageReading E' u)
    (g : (b.hom c).H) (f : (a.hom b).H) :
    a.compareH c a' c'
        (((E.bands.relTensor E.negative E.positive).cohomologyCategory.comp
          a.obj b.obj c.obj).f (g ⊗ₜ[k] f)) =
      ((E'.bands.relTensor E'.negative E'.positive).cohomologyCategory.comp
        a'.obj b'.obj c'.obj).f (b.compareH c b' c' g ⊗ₜ[k] a.compareH b a' b' f) := by
  rw [compareH_eq_iff, toFaceH_comp, toFaceH_comp]
  rw [← (b.compareH_eq_iff c b' c' g _).mp rfl, ← (a.compareH_eq_iff b a' b' f _).mp rfl]

/-- The comparison intertwines precomposition by the source end class and
postcomposition by the target end class (F l.2748–2754, 2770–2772). For band
insertions, `compareH_insert_iff` characterizes the required matching. -/
theorem compareH_endActions (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t) (f : (a.hom b).H)
    {p : (a.hom a).H} {p' : (a'.hom a').H} {q : (b.hom b).H} {q' : (b'.hom b').H}
    (hp : a.compareH a a' a' p = p') (hq : b.compareH b b' b' q = q') :
    let R := (E.bands.relTensor E.negative E.positive).cohomologyCategory
    let R' := (E'.bands.relTensor E'.negative E'.positive).cohomologyCategory
    a.compareH b a' b' ((R.comp a.obj a.obj b.obj).f (f ⊗ₜ[k] p)) =
      (R'.comp a'.obj a'.obj b'.obj).f (a.compareH b a' b' f ⊗ₜ[k] p') ∧
    a.compareH b a' b' ((R.comp a.obj b.obj b.obj).f (q ⊗ₜ[k] f)) =
      (R'.comp a'.obj b'.obj b'.obj).f (q' ⊗ₜ[k] a.compareH b a' b' f) :=
  ⟨by simpa only [hp] using a.compareH_comp a b a' a' b' f p,
    by simpa only [hq] using a.compareH_comp b b a' b' b' q f⟩

end PageReading

end ExoticS4.MarkedExcision
