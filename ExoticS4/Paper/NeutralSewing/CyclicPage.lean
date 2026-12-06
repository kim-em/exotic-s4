/-
The common pants-page self-cut in F l.263–266 and X l.2675–2687.
-/
module

public import ExoticS4.Lib.Strict.GluedHom
public import ExoticS4.Lib.Strict.MixedTraceFubini
public import ExoticS4.Lib.Strict.TraceLayerUpperBound
public import ExoticS4.Lib.Strict.TracePushforward
public import ExoticS4.Lib.Strict.TraceQuasiIso

/-!
# Appended coefficients on the common pants page

The disk models must compare to `Hom(m · a, b · n)` at both band indices and
respect both page actions. The page bar can first be formed over a category
of planar generators. The geometry must supply the disk models, the
restriction comparison for the planar bands, and the marked self-gluing map.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.DGBicat

open DGCat GComplex

variable {k : Type} [CommRing k] {A : DGBicat k} (M : A.BimoduleFamily)
  (m n : Σ p : A.Conf, (M.Cat p p).Obj) {D : DGCat k}
  (J : DGFunctor D (A.Cat m.1 n.1))

/-- The appended Hom restricted to the chosen page bands in both variables
(F l.263–264, X l.2677–2679). -/
abbrev pageCoefficient : Bimodule D D :=
  ((M.homBimodule m.2 n.2).restrictSource J).restrictTarget J

/-- Include the cyclic bar on the chosen page bands in the full self-cut bar
(F l.263–266, X l.2677–2679). -/
def pageBandComparison : Hom (Trace.complex (pageCoefficient M m n J)) (traceHom M m n) :=
  Trace.pushHom (F := J) (Bimodule.Hom.id _)

variable {P : Bimodule D D} (disk : Bimodule.Hom P (pageCoefficient M m n J))

/-- Replace all appended coefficients by their disk models, then place the
result in the full self-cut bar (F l.263–266, X l.2677–2683). -/
def comparePageDisks : Hom (Trace.complex P) (traceHom M m n) :=
  (pageBandComparison M m n J).comp (Trace.mapHom disk)

/-- A length-zero disk representative is evaluated at the same joining band
in the full self-cut bar (F l.264–265). -/
theorem comparePageDisks_insert (a : D.Obj) (x : (P.obj a a).V) :
    (comparePageDisks M m n J disk).f ((Trace.insertZeroHom P a).f x) =
      (traceInsert M m n (J.obj a)).f ((disk.app a a).f x) := by
  change (pageBandComparison M m n J).f ((Trace.mapHom disk).f (Trace.insertZero P a x)) = _
  rw [Trace.mapHom_insertZero]
  exact Trace.pushHom_insertZero (F := J) (Bimodule.Hom.id (pageCoefficient M m n J))
    a ((disk.app a a).f x)

section Field

variable {K : Type} [Field K] {B : DGBicat K} (N : B.BimoduleFamily)
  (u v : Σ p : B.Conf, (N.Cat p p).Obj) {E : DGCat K}
  (I : DGFunctor E (B.Cat u.1 v.1))
  {Q : Bimodule E E} (recut : Bimodule.Hom Q (pageCoefficient N u v I))

/-- The full self-cut comparison is a quasi-isomorphism if the disk
comparisons are objectwise quasi-isomorphisms and the chosen page bands
compute the full trace (F l.263–266, X l.2677–2683). -/
theorem comparePageDisks_quasiIso (hDisk : ∀ a b, (recut.app a b).QuasiIso)
    (hBands : (pageBandComparison N u v I).QuasiIso) :
    (comparePageDisks N u v I recut).QuasiIso := by
  change Function.Bijective ((pageBandComparison N u v I).comp (Trace.mapHom recut)).mapH
  rw [show ((pageBandComparison N u v I).comp (Trace.mapHom recut)).mapH =
    (pageBandComparison N u v I).mapH ∘ₗ (Trace.mapHom recut).mapH from
      LinearMap.ext ((pageBandComparison N u v I).mapH_comp (Trace.mapHom recut))]
  exact hBands.comp (Trace.mapHom_quasiIso recut hDisk)

/-- The Hom in the uncut piece has the same nonpositive cohomological bound,
uniform in quantum degree, once the geometric self-cut and planar-band
comparisons are quasi-isomorphisms and the disk bounds hold (X l.2675–2687). -/
theorem pageCohHLE_of_disks {V : GComplex K} (glue : Hom (traceHom N u v) V)
    (hGlue : glue.QuasiIso) (hBands : (pageBandComparison N u v I).QuasiIso)
    (hDisk : ∀ a b, (recut.app a b).QuasiIso) (hPage : ∀ a b, (E.Hom a b).CohHLE 0)
    (hCoeff : ∀ a b, (Q.obj a b).CohHLE 0) : V.CohHLE 0 :=
  CohHLE.of_surjective glue hGlue.2
    (CohHLE.of_surjective (comparePageDisks N u v I recut)
      (comparePageDisks_quasiIso N u v I recut hDisk hBands).2
      (Trace.complexCohHLE Q hPage hCoeff))

end Field

end ExoticS4.Strict.DGBicat
