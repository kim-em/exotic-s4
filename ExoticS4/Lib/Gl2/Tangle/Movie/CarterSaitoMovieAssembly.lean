/- Unified 15-move Carter–Saito movie catalog and spherical local-move bridge (C3 / K.4). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM1
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM2
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM3
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM4
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Value
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8Clip
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9Clip
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Clip
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Value
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM11Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12PositiveDecorated
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM13
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14Compression
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Clip
public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Gl2.Tangle.Movie.Symmetry
public import ExoticS4.Lib.Movie.SphericalEvaluation

/-!
# Unified Carter–Saito Movie-Move Assembly (`MM1–MM15`)

Assembles all fifteen proved Carter–Saito movie moves (`MM1–MM15`) in the shaded `gl(2)` foam
category into a single uniform catalog with:

1. Uniform `ComparisonData`, `DiagramContext` placement, `SymmetryOrbit` propagation,
   `SignedEvaluatorComparison`, and reduced `LinkHomology` invariance wrappers for every move
   `MM1–MM15` (including upgrading the assembled 4-step `MM10Clip` clips from alternating-line
   phase agreement to full chain homotopy via `MM10.wordInverse` and `MM10.stillIso`).
2. A single inductive catalog `CarterSaitoMove` covering all 15 Carter–Saito movie moves
   `MM1–MM15` (both forward and reverse time directions, uniform and mixed signs, undotted and
   decorated variants), together with unified chain-homotopy, symmetry-orbit, signed-evaluator,
   and link-homology dispatchers.
3. The `CarterSaitoChartComparison` record and `SignedSphericalMovies.ofCarterSaitoCatalog`
   builder reducing `SignedSphericalMovies.localComparison` directly to chart comparisons against
   the unified catalog (plus `recut`, `reidemeister`, and `sweepAround`).

References: Bar-Natan §8.3 (Figures 11–13, l.1695–1945), ETW Lemmas 4.12–4.18, Paper F
l.582–605, 1272–1354 (C3 / K.4).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.CarterSaito

open CategoryTheory
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.Movie
open ExoticS4.Gl2.Tangle.MovieMove

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### Section 1: Generic homotopy, symmetry-orbit, and link-homology helpers -/

/-- Homotopic chain homotopy equivalences have homotopic inverses. -/
theorem hequiv_inv_homotopic {A : Type*} [Category A] [Preadditive A] {K L : Cx A}
    (e₁ e₂ : Cx.HEquiv K L) (h : Cx.Homotopic e₁.hom e₂.hom) :
    Cx.Homotopic e₁.inv e₂.inv := by
  have h1 : Cx.Homotopic ((e₁.inv ≫ e₁.hom) ≫ e₂.inv) (𝟙 L ≫ e₂.inv) :=
    e₁.inv_hom.comp_left e₂.inv
  have h2 : Cx.Homotopic (e₁.inv ≫ e₁.hom ≫ e₂.inv) (e₁.inv ≫ e₂.hom ≫ e₂.inv) :=
    (h.comp_left e₂.inv).comp_right e₁.inv
  have h3 : Cx.Homotopic (e₁.inv ≫ e₂.hom ≫ e₂.inv) (e₁.inv ≫ 𝟙 K) :=
    e₂.hom_inv.comp_right e₁.inv
  rw [Category.assoc, Category.id_comp] at h1
  rw [Category.comp_id] at h3
  exact h3.symm.trans (h2.symm.trans h1)

/-- Any `SignedEvaluatorComparison` against a holding `ComparisonData` yields a chain homotopy. -/
theorem comparison_signedEval_homotopic {d : ComparisonData (P := P) (k := k)} (hd : d.Holds)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  h.homotopic hd

/-- Any `SignedEvaluatorComparison` against an orbit member of a holding `ComparisonData`
yields a chain homotopy with scalar `+1`. -/
theorem comparison_orbit_signedEval_homotopic {base d : ComparisonData (P := P) (k := k)}
    (hbase : base.Holds) (o : SymmetryOrbit base d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  h.homotopic (o.holds hbase)

/-- A holding `ComparisonData` induces identical linear maps on reduced Hom homology
out of any vacuum complex. -/
theorem comparison_mapFrom_eq {d : ComparisonData (P := P) (k := k)} (hd : d.Holds)
    (vacuum : Cx (FoamCat P k d.boundary)) :
    FoamCat.Reduced.mapFrom vacuum d.left = FoamCat.Reduced.mapFrom vacuum d.right :=
  FoamCat.Reduced.mapFrom_homotopic vacuum hd

/-- Any orbit member of a holding `ComparisonData` induces identical linear maps on
reduced Hom homology out of any vacuum complex. -/
theorem comparison_orbit_mapFrom_eq {base d : ComparisonData (P := P) (k := k)}
    (hbase : base.Holds) (o : SymmetryOrbit base d) (vacuum : Cx (FoamCat P k d.boundary)) :
    FoamCat.Reduced.mapFrom vacuum d.left = FoamCat.Reduced.mapFrom vacuum d.right :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (o.holds hbase)

/-- Signed evaluator readings compared to an orbit member of a holding `ComparisonData`
induce identical maps on reduced Hom homology out of any vacuum complex. -/
theorem comparison_orbit_signedEval_mapFrom_eq {base d : ComparisonData (P := P) (k := k)}
    (hbase : base.Holds) (o : SymmetryOrbit base d)
    (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (comparison_orbit_signedEval_homotopic hbase o source
    target h)

/-- Placing homotopic local chain maps in any `DiagramContext` preserves the induced linear map
on reduced Hom homology out of any vacuum complex (including closed link homology). -/
theorem context_mapFrom_eq {C D : Type} (H : DiagramContext P k C D)
    {X Y : Diagram P k C} {φ ψ : X.complex ⟶ Y.complex} (h : Cx.Homotopic φ ψ)
    (vacuum : Cx (FoamCat P k D)) :
    FoamCat.Reduced.mapFrom vacuum (H.map φ) = FoamCat.Reduced.mapFrom vacuum (H.map ψ) :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (H.map_homotopic h)

/-- Signed evaluator readings of closed framed movies compared to an orbit member of a holding
`ComparisonData` induce identical maps on closed link homology (`mapLinkHomology`). -/
theorem comparison_orbit_linkHomology_eq {Label : Type}
    {T : ExoticS4.Movie.LocalTemplates P k Label}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      ExoticS4.Movie.TemplateEvent T D E → (D.complex ⟶ E.complex))
    {B : ExoticS4.Movie.DiagramBoundary Empty}
    {D E : ExoticS4.Movie.FramedDiagram P k B}
    {film film' : ExoticS4.Movie.FramedMovie T D E}
    {base : ComparisonData (P := P) (k := k)} (hbase : base.Holds)
    {U V : Cx (FoamCat P k Empty)} {refLeft refRight : U ⟶ V}
    (o : SymmetryOrbit base (.ofMaps refLeft refRight))
    (source : D.diagram.complex ≅ U) (target : E.diagram.complex ≅ V)
    (h : SignedEvaluatorComparison source target
      (film.rawMap eventMap) (film'.rawMap eventMap) refLeft refRight Cx.Homotopic) :
    film.mapLinkHomology eventMap = film'.mapLinkHomology eventMap :=
  ExoticS4.Movie.FramedMovie.mapLinkHomology_eq eventMap
    (comparison_orbit_signedEval_homotopic hbase o source target h)

/-- Package either direction of a pair of chain homotopy equivalences as `ComparisonData`. -/
def ofHEquivPair {C : Type} {K L : Cx (FoamCat P k C)} (e₁ e₂ : Cx.HEquiv K L)
    (forward : Bool) : ComparisonData (P := P) (k := k) :=
  match forward with
  | true => .ofMaps e₁.hom e₂.hom
  | false => .ofMaps e₁.inv e₂.inv

/-- A chain homotopy between `e₁.hom` and `e₂.hom` makes both directions of `ofHEquivPair`
hold with scalar `+1`. -/
theorem ofHEquivPair_holds {C : Type} {K L : Cx (FoamCat P k C)} (e₁ e₂ : Cx.HEquiv K L)
    (h : Cx.Homotopic e₁.hom e₂.hom) :
    (forward : Bool) → (ofHEquivPair e₁ e₂ forward).Holds
  | true => h
  | false => hequiv_inv_homotopic e₁ e₂ h

/-! ### Section 2: Reverse-time MM6/MM10 and full chain homotopy for `MM10Clip` -/

/-- Reverse-time MM6 comparison: `uniformEquivalence.inv` is homotopic to
`mixedEquivalence.inv` with scalar `+1` (ETW Lemma 4.12). -/
theorem mm6_inv_homotopic (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (MM6.uniformEquivalence (P := P) (k := k)).inv MM6.mixedEquivalence.inv :=
  hequiv_inv_homotopic MM6.uniformEquivalence MM6.mixedEquivalence (MM6.comparison hinj)

/-- Reverse-time MM10 word comparison: `positiveSide.inv` is homotopic to
`negativeSide.inv` with scalar `+1` (ETW Lemma 4.16). -/
theorem mm10Word_inv_homotopic (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (MM10.positiveSide (P := P) (k := k)).inv MM10.negativeSide.inv :=
  hequiv_inv_homotopic MM10.positiveSide MM10.negativeSide (MM10.comparison hinj)

private theorem smulMap_comp {C : Type} {K L M : Cx (FoamCat P k C)} (c : k)
    (f : K ⟶ L) (g : L ⟶ M) :
    Cx.smulMap c f ≫ g = Cx.smulMap c (f ≫ g) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun i j => ?_
  change (∑ t, (c • f.f i t) ≫ g.f t j) = c • ∑ t, f.f i t ≫ g.f t j
  simp only [Linear.smul_comp, Finset.smul_sum]

private theorem smulMap_one {C : Type} {K L : Cx (FoamCat P k C)} (f : K ⟶ L) :
    Cx.smulMap (1 : k) f = f :=
  Cx.hom_ext (funext fun i => funext fun j => one_smul k (f.f i j))

private theorem hequiv_trans_ofIso_symm_hom {A : Type*} [Category A] [Preadditive A]
    {K L M : Cx A} (e : Cx.HEquiv K L) (Φ : M ≅ L) :
    (e.trans (Cx.HEquiv.ofIso Φ.symm)).hom ≫ Φ.hom = e.hom := by
  change (e.hom ≫ Φ.inv) ≫ Φ.hom = e.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem hequiv_homotopic_unit_of_iso {C : Type} {K L M : Cx (FoamCat P k C)}
    (Φ : M ≅ L) (S : Cx.SimpleLocalHom (k := k) M M) (hS : S.generator = 𝟙 M)
    (e₁ e₂ : Cx.HEquiv K L) :
    ∃ u : kˣ, Cx.Homotopic e₁.hom (Cx.smulMap (u : k) e₂.hom) := by
  obtain ⟨u, hu, -⟩ := S.existsUnique_unit hS
    (e₂.trans (Cx.HEquiv.ofIso Φ.symm)) (e₁.trans (Cx.HEquiv.ofIso Φ.symm))
  refine ⟨u, ?_⟩
  have hcomp := hu.comp_left Φ.hom
  rw [hequiv_trans_ofIso_symm_hom, smulMap_comp, hequiv_trans_ofIso_symm_hom] at hcomp
  exact hcomp

/-- Full chain homotopy between the assembled 4-step `MM10Clip` clips `leftClip` and
`rightClip` on the common placed endpoint chart (`Placed.diagram true 0` to
`Placed.diagram true 4`), upgrading `MM10.mm10_phase_agreement` via `MM10.wordInverse`
and `MM10.stillIso` (ETW Lemma 4.16). -/
theorem mm10Clip_homotopic (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (MM10.leftClip (P := P) (k := k)).hom MM10.rightClip.hom := by
  obtain ⟨u, hscaled⟩ := hequiv_homotopic_unit_of_iso (MM10.stillIso (P := P) (k := k) true 4)
    ((MM10.wordInverse (P := P) (k := k) (MM10.letters (MM10.still true 4))).simple
      MM10.even hinj) rfl MM10.leftClip MM10.rightClip
  have hu1 : (u : k) = 1 := by
    refine hinj ?_
    let s0 := MM10.stillTest (P := P) (k := k) true 0
    let s4 := MM10.stillTest (P := P) (k := k) true 4
    have hphase := MM10.mm10_phase_agreement (P := P) (k := k)
    have hentry := s0.entry_homotopic s4 hscaled
    have hsmul : s0.entry s4 (Cx.smulMap (u : k) (MM10.rightClip (P := P) (k := k)).hom).f =
        (u : k) • s0.entry s4 (MM10.rightClip (P := P) (k := k)).hom.f := rfl
    have hR1 : s0.entry s4 (MM10.rightClip (P := P) (k := k)).hom.f = 1 :=
      hphase.1.symm.trans hphase.2.1
    rw [hsmul, hR1, Algebra.smul_def, mul_one, hphase.2.1] at hentry
    exact hentry.symm.trans (map_one _).symm
  rw [hu1, smulMap_one] at hscaled
  exact hscaled

/-- Reverse-time full chain homotopy between `MM10.leftClip.inv` and `MM10.rightClip.inv`. -/
theorem mm10Clip_inv_homotopic (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (MM10.leftClip (P := P) (k := k)).inv MM10.rightClip.inv :=
  hequiv_inv_homotopic MM10.leftClip MM10.rightClip (mm10Clip_homotopic hinj)

/-! ### Section 3: Uniform `ComparisonData`, placement, symmetry-orbit, and evaluator wrappers -/

/-! #### MM1: strand-side R1 round trip -/

/-- `ComparisonData` packaging MM1 (positive or negative curl insertion then removal). -/
def mm1Data (positive : Bool) : ComparisonData (P := P) (k := k) :=
  match positive with
  | true => .ofMaps ((MM1.positive (P := P) (k := k)).map ReidemeisterEvent.map)
      (MM1.positiveIdentity.map ReidemeisterEvent.map)
  | false => .ofMaps ((MM1.negative (P := P) (k := k)).map ReidemeisterEvent.map)
      (MM1.negativeIdentity.map ReidemeisterEvent.map)

/-- MM1 holds with scalar `+1` for both curl signs. -/
theorem mm1_holds (positive : Bool) : (mm1Data (P := P) (k := k) positive).Holds := by
  cases positive
  · exact MM1.negative_comparison
  · exact MM1.positive_comparison

/-- MM1 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm1_orbit (positive : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm1Data positive) d) : d.Holds :=
  o.holds (mm1_holds positive)

/-- MM1 in any one-hole `DiagramContext` preserves reduced Hom homology. -/
theorem mm1_context_mapFrom_eq {C : Type} (H : DiagramContext P k Unit C)
    (vacuum : Cx (FoamCat P k C)) (positive : Bool) :
    match positive with
    | true =>
      FoamCat.Reduced.mapFrom vacuum ((Movie.inContext H MM1.positive).map ReidemeisterEvent.map) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM1.positiveIdentity).map ReidemeisterEvent.map)
    | false =>
      FoamCat.Reduced.mapFrom vacuum ((Movie.inContext H MM1.negative).map ReidemeisterEvent.map) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM1.negativeIdentity).map ReidemeisterEvent.map) := by
  cases positive
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM1.negative_inContext H)
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM1.positive_inContext H)

/-- Signed evaluator comparison for any orbit member of MM1 yields a chain homotopy. -/
theorem mm1_signedEval_homotopic (positive : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm1Data positive) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm1_holds positive) o source target h

/-- Signed evaluator comparison for any orbit member of MM1 preserves reduced Hom homology. -/
theorem mm1_signedEval_mapFrom_eq (positive : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm1Data positive) d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm1_holds positive) o vacuum source target h

/-! #### MM2: curl-side R1 round trip -/

/-- `ComparisonData` packaging MM2 (positive or negative curl removal then insertion). -/
def mm2Data (positive : Bool) : ComparisonData (P := P) (k := k) :=
  match positive with
  | true => .ofMaps ((MM2.positive (P := P) (k := k)).map ReidemeisterEvent.map)
      (MM2.positiveIdentity.map ReidemeisterEvent.map)
  | false => .ofMaps ((MM2.negative (P := P) (k := k)).map ReidemeisterEvent.map)
      (MM2.negativeIdentity.map ReidemeisterEvent.map)

/-- MM2 holds with scalar `+1` for both curl signs. -/
theorem mm2_holds (positive : Bool) : (mm2Data (P := P) (k := k) positive).Holds := by
  cases positive
  · exact MM2.negative_comparison
  · exact MM2.positive_comparison

/-- MM2 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm2_orbit (positive : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm2Data positive) d) : d.Holds :=
  o.holds (mm2_holds positive)

/-- MM2 in any one-hole `DiagramContext` preserves reduced Hom homology. -/
theorem mm2_context_mapFrom_eq {C : Type} (H : DiagramContext P k Unit C)
    (vacuum : Cx (FoamCat P k C)) (positive : Bool) :
    match positive with
    | true =>
      FoamCat.Reduced.mapFrom vacuum ((Movie.inContext H MM2.positive).map ReidemeisterEvent.map) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM2.positiveIdentity).map ReidemeisterEvent.map)
    | false =>
      FoamCat.Reduced.mapFrom vacuum ((Movie.inContext H MM2.negative).map ReidemeisterEvent.map) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM2.negativeIdentity).map ReidemeisterEvent.map) := by
  cases positive
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM2.negative_inContext H)
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM2.positive_inContext H)

/-- Signed evaluator comparison for any orbit member of MM2 yields a chain homotopy. -/
theorem mm2_signedEval_homotopic (positive : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm2Data positive) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm2_holds positive) o source target h

/-- Signed evaluator comparison for any orbit member of MM2 preserves reduced Hom homology. -/
theorem mm2_signedEval_mapFrom_eq (positive : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm2Data positive) d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm2_holds positive) o vacuum source target h

/-! #### MM3: matching-side R2 round trip -/

/-- `ComparisonData` packaging MM3 (antiparallel or parallel R2 insertion then removal). -/
def mm3Data (parallel : Bool) : ComparisonData (P := P) (k := k) :=
  match parallel with
  | false => .ofMaps ((MM3.antiparallel (P := P) (k := k)).map ReidemeisterEvent.map)
      (MM3.stationary.map ReidemeisterEvent.map)
  | true => .ofMaps ((MM3.parallel (P := P) (k := k)).map ReidemeisterEvent.map)
      (MM3.parallelIdentity.map ReidemeisterEvent.map)

/-- MM3 holds with scalar `+1` for both antiparallel and parallel alignments. -/
theorem mm3_holds (parallel : Bool) : (mm3Data (P := P) (k := k) parallel).Holds := by
  cases parallel
  · exact MM3.antiparallel_comparison
  · exact MM3.parallel_comparison

/-- MM3 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm3_orbit (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm3Data parallel) d) : d.Holds :=
  o.holds (mm3_holds parallel)

/-- MM3 in any two-strand `DiagramContext` preserves reduced Hom homology. -/
theorem mm3_context_mapFrom_eq {C : Type} (H : DiagramContext P k Bool C)
    (vacuum : Cx (FoamCat P k C)) (parallel : Bool) :
    match parallel with
    | false =>
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM3.antiparallel).map ReidemeisterEvent.map) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM3.stationary).map ReidemeisterEvent.map)
    | true =>
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM3.parallel).map ReidemeisterEvent.map) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM3.parallelIdentity).map ReidemeisterEvent.map) := by
  cases parallel
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM3.antiparallel_inContext H)
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM3.parallel_inContext H)

/-- Signed evaluator comparison for any orbit member of MM3 yields a chain homotopy. -/
theorem mm3_signedEval_homotopic (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm3Data parallel) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm3_holds parallel) o source target h

/-- Signed evaluator comparison for any orbit member of MM3 preserves reduced Hom homology. -/
theorem mm3_signedEval_mapFrom_eq (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm3Data parallel) d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm3_holds parallel) o vacuum source target h

/-! #### MM4: bigon-side R2 round trip -/

/-- `ComparisonData` packaging MM4 (antiparallel or parallel R2 removal then insertion). -/
def mm4Data (parallel : Bool) : ComparisonData (P := P) (k := k) :=
  match parallel with
  | false => .ofMaps ((MM4.antiparallel (P := P) (k := k)).map ReidemeisterEvent.map)
      (MM4.stationary.map ReidemeisterEvent.map)
  | true => .ofMaps ((MM4.parallel (P := P) (k := k)).map ReidemeisterEvent.map)
      (MM4.parallelIdentity.map ReidemeisterEvent.map)

/-- MM4 holds with scalar `+1` for both antiparallel and parallel alignments. -/
theorem mm4_holds (parallel : Bool) : (mm4Data (P := P) (k := k) parallel).Holds := by
  cases parallel
  · exact MM4.antiparallel_comparison
  · exact MM4.parallel_comparison

/-- MM4 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm4_orbit (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm4Data parallel) d) : d.Holds :=
  o.holds (mm4_holds parallel)

/-- MM4 in any two-strand `DiagramContext` preserves reduced Hom homology. -/
theorem mm4_context_mapFrom_eq {C : Type} (H : DiagramContext P k Bool C)
    (vacuum : Cx (FoamCat P k C)) (parallel : Bool) :
    match parallel with
    | false =>
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM4.antiparallel).map ReidemeisterEvent.map) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM4.stationary).map ReidemeisterEvent.map)
    | true =>
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM4.parallel).map ReidemeisterEvent.map) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.inContext H MM4.parallelIdentity).map ReidemeisterEvent.map) := by
  cases parallel
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM4.antiparallel_inContext H)
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM4.parallel_inContext H)

/-- Signed evaluator comparison for any orbit member of MM4 yields a chain homotopy. -/
theorem mm4_signedEval_homotopic (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm4Data parallel) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm4_holds parallel) o source target h

/-- Signed evaluator comparison for any orbit member of MM4 preserves reduced Hom homology. -/
theorem mm4_signedEval_mapFrom_eq (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm4Data parallel) d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm4_holds parallel) o vacuum source target h

/-! #### MM5: R3 and its inverse (uniform and mixed signs) -/

/-- `ComparisonData` packaging uniform-sign MM5 in both time orders. -/
def mm5UniformData (positive startLeft : Bool) : ComparisonData (P := P) (k := k) :=
  match startLeft with
  | true => .ofMaps ((MM5.leftClip (P := P) (k := k) positive).map (MM5.uniformEventMap positive))
      ((MM5.leftIdentity positive).map (MM5.uniformEventMap positive))
  | false => .ofMaps ((MM5.rightClip (P := P) (k := k) positive).map (MM5.uniformEventMap positive))
      ((MM5.rightIdentity positive).map (MM5.uniformEventMap positive))

/-- Uniform-sign MM5 holds with scalar `+1` for all signs and time orders. -/
theorem mm5Uniform_holds (positive startLeft : Bool) :
    (mm5UniformData (P := P) (k := k) positive startLeft).Holds := by
  cases startLeft
  · exact (MM5.uniformComparison positive).2
  · exact (MM5.uniformComparison positive).1

/-- Uniform-sign MM5 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm5Uniform_orbit (positive startLeft : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm5UniformData positive startLeft) d) : d.Holds :=
  o.holds (mm5Uniform_holds positive startLeft)

/-- Uniform-sign MM5 in any three-strand `DiagramContext` preserves reduced Hom homology. -/
theorem mm5Uniform_context_mapFrom_eq {C : Type} (H : DiagramContext P k (Fin 3) C)
    (vacuum : Cx (FoamCat P k C)) (positive startLeft : Bool) :
    match startLeft with
    | true =>
      FoamCat.Reduced.mapFrom vacuum
        (H.map ((MM5.leftClip positive).map (MM5.uniformEventMap positive))) =
      FoamCat.Reduced.mapFrom vacuum
        (H.map ((MM5.leftIdentity positive).map (MM5.uniformEventMap positive)))
    | false =>
      FoamCat.Reduced.mapFrom vacuum
        (H.map ((MM5.rightClip positive).map (MM5.uniformEventMap positive))) =
      FoamCat.Reduced.mapFrom vacuum
        (H.map ((MM5.rightIdentity positive).map (MM5.uniformEventMap positive))) := by
  cases startLeft
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM5.uniformRight_inContext positive H)
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (MM5.uniformLeft_inContext positive H)

/-- Signed evaluator comparison for any orbit member of uniform-sign MM5. -/
theorem mm5Uniform_signedEval_homotopic (positive startLeft : Bool)
    {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm5UniformData positive startLeft) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm5Uniform_holds positive startLeft) o source target h

/-- `ComparisonData` packaging mixed-sign MM5 in both time orders. -/
def mm5MixedData (startLeft p q : Bool) : ComparisonData (P := P) (k := k) :=
  .ofMaps ((MM5.Mixed.clip (P := P) (k := k) startLeft p q).map (MM5.Mixed.eventMap p q))
    ((Movie.identity (MM5.Mixed.endpoint startLeft p q)).map (MM5.Mixed.eventMap p q))

/-- Mixed-sign MM5 holds with scalar `+1` for all sign choices and time orders. -/
theorem mm5Mixed_holds (startLeft p q : Bool) :
    (mm5MixedData (P := P) (k := k) startLeft p q).Holds :=
  MM5.Mixed.comparison startLeft p q

/-- Mixed-sign MM5 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm5Mixed_orbit (startLeft p q : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm5MixedData startLeft p q) d) : d.Holds :=
  o.holds (mm5Mixed_holds startLeft p q)

/-- Mixed-sign MM5 in any three-strand `DiagramContext` preserves reduced Hom homology. -/
theorem mm5Mixed_context_mapFrom_eq {C : Type} (H : DiagramContext P k (Fin 3) C)
    (vacuum : Cx (FoamCat P k C)) (startLeft p q : Bool) :
    FoamCat.Reduced.mapFrom vacuum
        (((MM5.Mixed.clip startLeft p q).inContext H).map (MM5.Mixed.eventMap p q)) =
      FoamCat.Reduced.mapFrom vacuum
        ((Movie.identity (H.plug (MM5.Mixed.endpoint startLeft p q))).map
          (MM5.Mixed.eventMap p q)) :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (MM5.Mixed.placed_comparison startLeft p q H)

/-- Signed evaluator comparison for any orbit member of mixed-sign MM5. -/
theorem mm5Mixed_signedEval_homotopic (startLeft p q : Bool)
    {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm5MixedData startLeft p q) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm5Mixed_holds startLeft p q) o source target h

/-! #### MM6: R2 + R3 tangency slide (ETW Lemma 4.12) -/

/-- `ComparisonData` packaging MM6 in forward or reverse time order. -/
def mm6Data (forward : Bool) : ComparisonData (P := P) (k := k) :=
  match forward with
  | true => .ofMaps (MM6.uniformEquivalence (P := P) (k := k)).hom MM6.mixedEquivalence.hom
  | false => .ofMaps (MM6.uniformEquivalence (P := P) (k := k)).inv MM6.mixedEquivalence.inv

/-- MM6 holds with scalar `+1` in both time directions when `algebraMap k R` is injective. -/
theorem mm6_holds (hinj : Function.Injective (algebraMap k R)) (forward : Bool) :
    (mm6Data (P := P) (k := k) forward).Holds := by
  cases forward
  · exact mm6_inv_homotopic hinj
  · exact MM6.comparison hinj

/-- MM6 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm6_orbit (hinj : Function.Injective (algebraMap k R)) (forward : Bool)
    {d : ComparisonData (P := P) (k := k)} (o : SymmetryOrbit (mm6Data forward) d) : d.Holds :=
  o.holds (mm6_holds hinj forward)

/-- MM6 placed in any three-strand `DiagramContext` yields chain-homotopic maps. -/
theorem mm6_inContext (hinj : Function.Injective (algebraMap k R))
    {C : Type} (H : DiagramContext P k (Fin 3) C) (forward : Bool) :
    match forward with
    | true =>
      Cx.Homotopic (H.map (X := MM6.sourceDiagram true) (Y := MM6.survivingPair)
          MM6.uniformEquivalence.hom)
        (H.map (X := MM6.sourceDiagram true) (Y := MM6.survivingPair) MM6.mixedEquivalence.hom)
    | false =>
      Cx.Homotopic (H.map (X := MM6.survivingPair) (Y := MM6.sourceDiagram true)
          MM6.uniformEquivalence.inv)
        (H.map (X := MM6.survivingPair) (Y := MM6.sourceDiagram true)
          MM6.mixedEquivalence.inv) := by
  cases forward
  · exact H.map_homotopic (mm6_inv_homotopic hinj)
  · exact H.map_homotopic (MM6.comparison hinj)

/-- Signed evaluator comparison for any orbit member of MM6 yields a chain homotopy. -/
theorem mm6_signedEval_homotopic (hinj : Function.Injective (algebraMap k R)) (forward : Bool)
    {d : ComparisonData (P := P) (k := k)} (o : SymmetryOrbit (mm6Data forward) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm6_holds hinj forward) o source target h

/-- Signed evaluator comparison for any orbit member of MM6 preserves reduced Hom homology. -/
theorem mm6_signedEval_mapFrom_eq (hinj : Function.Injective (algebraMap k R)) (forward : Bool)
    {d : ComparisonData (P := P) (k := k)} (o : SymmetryOrbit (mm6Data forward) d)
    (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm6_holds hinj forward) o vacuum source target h

/-! #### MM7: two R1 insertions and bent R2 removal -/

/-- `ComparisonData` packaging signed MM7 in forward or reverse time order. -/
def mm7Data (forward : Bool) : ComparisonData (P := P) (k := k) :=
  match forward with
  | true => .ofMaps (MM7.signedEquiv (P := P) (k := k)).hom
      (𝟙 ReidemeisterDiagram.positiveStrand.complex)
  | false => .ofMaps (MM7.signedEquiv (P := P) (k := k)).inv
      (𝟙 ReidemeisterDiagram.positiveStrand.complex)

/-- MM7 holds with scalar `+1` in both forward and reverse time directions. -/
theorem mm7_holds (forward : Bool) : (mm7Data (P := P) (k := k) forward).Holds := by
  cases forward
  · exact MM7.comparison.2
  · exact MM7.comparison.1

/-- MM7 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm7_orbit (forward : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm7Data forward) d) : d.Holds :=
  o.holds (mm7_holds forward)

/-- MM7 placed in any one-hole `DiagramContext` yields chain-homotopic maps. -/
theorem mm7_inContext {C : Type} (H : DiagramContext P k Unit C) (forward : Bool) :
    match forward with
    | true =>
      Cx.Homotopic (H.map (X := ReidemeisterDiagram.positiveStrand)
          (Y := ReidemeisterDiagram.positiveStrand) MM7.signedEquiv.hom)
        (𝟙 (H.plug ReidemeisterDiagram.positiveStrand).complex)
    | false =>
      Cx.Homotopic (H.map (X := ReidemeisterDiagram.positiveStrand)
          (Y := ReidemeisterDiagram.positiveStrand) MM7.signedEquiv.inv)
        (𝟙 (H.plug ReidemeisterDiagram.positiveStrand).complex) := by
  cases forward
  · exact .of_eq (by rw [MM7.signed_inv_eq_identity, DiagramContext.map_id])
  · exact .of_eq (by rw [MM7.signed_hom_eq_identity, DiagramContext.map_id])

/-- MM7 placed in any one-hole `DiagramContext` induces the identity on reduced Hom homology. -/
theorem mm7_context_mapFrom_eq {C : Type} (H : DiagramContext P k Unit C)
    (vacuum : Cx (FoamCat P k C)) (forward : Bool) :
    match forward with
    | true =>
      FoamCat.Reduced.mapFrom vacuum (H.map (X := ReidemeisterDiagram.positiveStrand)
        (Y := ReidemeisterDiagram.positiveStrand) MM7.signedEquiv.hom) = LinearMap.id
    | false =>
      FoamCat.Reduced.mapFrom vacuum (H.map (X := ReidemeisterDiagram.positiveStrand)
        (Y := ReidemeisterDiagram.positiveStrand) MM7.signedEquiv.inv) = LinearMap.id := by
  cases forward
  · exact (FoamCat.Reduced.mapFrom_homotopic vacuum (mm7_inContext H false)).trans
      (FoamCat.Reduced.mapFrom_id _ _)
  · exact (FoamCat.Reduced.mapFrom_homotopic vacuum (mm7_inContext H true)).trans
      (FoamCat.Reduced.mapFrom_id _ _)

/-- Signed evaluator comparison for any orbit member of MM7 yields a chain homotopy. -/
theorem mm7_signedEval_homotopic (forward : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm7Data forward) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm7_holds forward) o source target h

/-- Signed evaluator comparison for any orbit member of MM7 preserves reduced Hom homology. -/
theorem mm7_signedEval_mapFrom_eq (forward : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm7Data forward) d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm7_holds forward) o vacuum source target h

/-! #### MM8: curl sliding across a transverse strand (ETW Lemma 4.14) -/

/-- `ComparisonData` packaging MM8 in the strand-to-curl chart. -/
def mm8StrandData : ComparisonData (P := P) (k := k) :=
  .ofMaps (MM8.directFromStrand (P := P) (k := k)).hom MM8.tripleFromStrand.hom

/-- `ComparisonData` packaging MM8 in the physical `s < 0` vs `s > 0` chart. -/
def mm8PhysicalData (forward : Bool) : ComparisonData (P := P) (k := k) :=
  match forward with
  | true => .ofMaps (MM8.physicalDirectEquiv (P := P) (k := k)).hom MM8.physicalTripleEquiv.hom
  | false => .ofMaps (MM8.physicalDirectEquiv (P := P) (k := k)).inv MM8.physicalTripleEquiv.inv

/-- MM8 holds in the strand-to-curl chart with exact scalar `+1`. -/
theorem mm8Strand_holds : (mm8StrandData (P := P) (k := k)).Holds :=
  .of_eq MM8.tripleFromStrand_eq_direct.symm

/-- MM8 holds in the physical chart in both forward and reverse time directions. -/
theorem mm8Physical_holds (forward : Bool) : (mm8PhysicalData (P := P) (k := k) forward).Holds := by
  cases forward
  · exact MM8.physical_inv_homotopic
  · exact MM8.physical_homotopic

/-- MM8 (physical chart) propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm8Physical_orbit (forward : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm8PhysicalData forward) d) : d.Holds :=
  o.holds (mm8Physical_holds forward)

/-! #### MM9: overlapping parallel R2 expansion and contraction -/

/-- `ComparisonData` packaging MM9 in forward or reverse time order. -/
def mm9Data (forward : Bool) : ComparisonData (P := P) (k := k) :=
  match forward with
  | true => .ofMaps (MM9.movingEquiv (P := P) (k := k)).hom MM9.stationaryIso.hom
  | false => .ofMaps (MM9.movingEquiv (P := P) (k := k)).inv MM9.stationaryIso.inv

/-- MM9 holds with scalar `+1` in both forward and reverse time directions. -/
theorem mm9_holds (forward : Bool) : (mm9Data (P := P) (k := k) forward).Holds := by
  cases forward
  · exact MM9.moving_reverse_comparison
  · exact .of_eq MM9.moving_eq_stationary

/-- MM9 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm9_orbit (forward : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm9Data forward) d) : d.Holds :=
  o.holds (mm9_holds forward)

/-- MM9 placed in any two-strand `DiagramContext` yields chain-homotopic maps. -/
theorem mm9_inContext {C : Type} (H : DiagramContext P k Bool C) (forward : Bool) :
    match forward with
    | true =>
      Cx.Homotopic (H.map (X := ExoticS4.Movie.MM9Endpoints.Site.left.contracted)
          (Y := ExoticS4.Movie.MM9Endpoints.Site.right.contracted) MM9.movingEquiv.hom)
        (H.map (X := ExoticS4.Movie.MM9Endpoints.Site.left.contracted)
          (Y := ExoticS4.Movie.MM9Endpoints.Site.right.contracted) MM9.stationaryIso.hom)
    | false =>
      Cx.Homotopic (H.map (X := ExoticS4.Movie.MM9Endpoints.Site.right.contracted)
          (Y := ExoticS4.Movie.MM9Endpoints.Site.left.contracted) MM9.movingEquiv.inv)
        (H.map (X := ExoticS4.Movie.MM9Endpoints.Site.right.contracted)
          (Y := ExoticS4.Movie.MM9Endpoints.Site.left.contracted) MM9.stationaryIso.inv) := by
  cases forward
  · exact H.map_homotopic MM9.moving_reverse_comparison
  · exact .of_eq (congrArg _ MM9.moving_eq_stationary)

/-- MM9 placed in any two-strand `DiagramContext` preserves reduced Hom homology. -/
theorem mm9_context_mapFrom_eq {C : Type} (H : DiagramContext P k Bool C)
    (vacuum : Cx (FoamCat P k C)) (forward : Bool) :
    match forward with
    | true =>
      FoamCat.Reduced.mapFrom vacuum (H.map (X := ExoticS4.Movie.MM9Endpoints.Site.left.contracted)
        (Y := ExoticS4.Movie.MM9Endpoints.Site.right.contracted) MM9.movingEquiv.hom) =
      FoamCat.Reduced.mapFrom vacuum (H.map (X := ExoticS4.Movie.MM9Endpoints.Site.left.contracted)
        (Y := ExoticS4.Movie.MM9Endpoints.Site.right.contracted) MM9.stationaryIso.hom)
    | false =>
      FoamCat.Reduced.mapFrom vacuum (H.map (X := ExoticS4.Movie.MM9Endpoints.Site.right.contracted)
        (Y := ExoticS4.Movie.MM9Endpoints.Site.left.contracted) MM9.movingEquiv.inv) =
      FoamCat.Reduced.mapFrom vacuum (H.map (X := ExoticS4.Movie.MM9Endpoints.Site.right.contracted)
        (Y := ExoticS4.Movie.MM9Endpoints.Site.left.contracted) MM9.stationaryIso.inv) := by
  cases forward
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (mm9_inContext H false)
  · exact FoamCat.Reduced.mapFrom_homotopic vacuum (mm9_inContext H true)

/-- Signed evaluator comparison for any orbit member of MM9 yields a chain homotopy. -/
theorem mm9_signedEval_homotopic (forward : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm9Data forward) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm9_holds forward) o source target h

/-- Signed evaluator comparison for any orbit member of MM9 preserves reduced Hom homology. -/
theorem mm9_signedEval_mapFrom_eq (forward : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm9Data forward) d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm9_holds forward) o vacuum source target h

/-! #### MM10: four-strand tetrahedron move (word chart and assembled `MM10Clip` chart) -/

/-- `ComparisonData` packaging MM10 in the word chart (`MM10Value`), forward or reverse. -/
def mm10WordData (forward : Bool) : ComparisonData (P := P) (k := k) :=
  ofHEquivPair (MM10.positiveSide (P := P) (k := k)) MM10.negativeSide forward

/-- MM10 (word chart) holds with scalar `+1` in both time directions. -/
theorem mm10Word_holds (hinj : Function.Injective (algebraMap k R)) (forward : Bool) :
    (mm10WordData (P := P) (k := k) forward).Holds :=
  ofHEquivPair_holds (MM10.positiveSide (P := P) (k := k)) MM10.negativeSide
    (MM10.comparison hinj) forward

/-- MM10 (word chart) propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm10Word_orbit (hinj : Function.Injective (algebraMap k R)) (forward : Bool)
    {d : ComparisonData (P := P) (k := k)} (o : SymmetryOrbit (mm10WordData forward) d) :
    d.Holds :=
  o.holds (mm10Word_holds hinj forward)

/-- `ComparisonData` packaging the assembled 4-step `MM10Clip` clips (`leftClip` vs `rightClip`)
in forward or reverse time order. -/
def mm10ClipData (forward : Bool) : ComparisonData (P := P) (k := k) :=
  ofHEquivPair (MM10.leftClip (P := P) (k := k)) MM10.rightClip forward

/-- MM10 (`MM10Clip` placed chart) holds with scalar `+1` in both time directions. -/
theorem mm10Clip_holds (hinj : Function.Injective (algebraMap k R)) (forward : Bool) :
    (mm10ClipData (P := P) (k := k) forward).Holds :=
  ofHEquivPair_holds (MM10.leftClip (P := P) (k := k)) MM10.rightClip
    (mm10Clip_homotopic hinj) forward

/-- MM10 (`MM10Clip`) propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm10Clip_orbit (hinj : Function.Injective (algebraMap k R)) (forward : Bool)
    {d : ComparisonData (P := P) (k := k)} (o : SymmetryOrbit (mm10ClipData forward) d) :
    d.Holds :=
  o.holds (mm10Clip_holds hinj forward)

/-- MM10 (`MM10Clip`) placed in any four-strand `DiagramContext` yields chain-homotopic maps. -/
theorem mm10Clip_inContext (hinj : Function.Injective (algebraMap k R))
    {C : Type} (H : DiagramContext P k (Fin 4) C) (forward : Bool) :
    let D0 := ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord.Placed.diagram
      (P := P) (k := k) true 0
    let D4 := ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord.Placed.diagram
      (P := P) (k := k) true 4
    match forward with
    | true =>
      Cx.Homotopic (H.map (X := D0) (Y := D4) MM10.leftClip.hom)
        (H.map (X := D0) (Y := D4) MM10.rightClip.hom)
    | false =>
      Cx.Homotopic (H.map (X := D4) (Y := D0) MM10.leftClip.inv)
        (H.map (X := D4) (Y := D0) MM10.rightClip.inv) := by
  cases forward
  · exact H.map_homotopic (mm10Clip_inv_homotopic hinj)
  · exact H.map_homotopic (mm10Clip_homotopic hinj)

/-- Signed evaluator comparison for any orbit member of `MM10Clip` yields a chain homotopy. -/
theorem mm10Clip_signedEval_homotopic (hinj : Function.Injective (algebraMap k R)) (forward : Bool)
    {d : ComparisonData (P := P) (k := k)} (o : SymmetryOrbit (mm10ClipData forward) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm10Clip_holds hinj forward) o source target h

/-- Signed evaluator comparison for any orbit member of `MM10Clip` preserves reduced Hom
homology. -/
theorem mm10Clip_signedEval_mapFrom_eq (hinj : Function.Injective (algebraMap k R)) (forward : Bool)
    {d : ComparisonData (P := P) (k := k)} (o : SymmetryOrbit (mm10ClipData forward) d)
    (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm10Clip_holds hinj forward) o vacuum source target h

/-! #### MM11, MM12, MM13, MM14, MM15 -/

/-- `ComparisonData` packaging downward MM11 (birth + merging saddle vs cylinder). -/
def mm11DownData {C : Type} (X : FoamCat P k C) (a : X.E) : ComparisonData (P := P) (k := k) :=
  MM11MM12Symmetry.mm11 X a

/-- `ComparisonData` packaging upward MM11 (splitting saddle + death vs inverse cylinder). -/
def mm11UpData {C : Type} (X : FoamCat P k C) (a : X.E) : ComparisonData (P := P) (k := k) :=
  MM11MM12Symmetry.mm11Reverse X a

/-- Downward MM11 holds with exact scalar `+1`. -/
theorem mm11Down_holds {C : Type} (X : FoamCat P k C) (a : X.E) :
    (mm11DownData (P := P) (k := k) X a).Holds :=
  MM11.homotopic X a

/-- Upward MM11 holds with exact scalar `+1`. -/
theorem mm11Up_holds {C : Type} (X : FoamCat P k C) (a : X.E) :
    (mm11UpData (P := P) (k := k) X a).Holds :=
  MM11.reverseHomotopic X a

/-- `ComparisonData` packaging undotted downward MM12 (positive birth-curl). -/
def mm12DownData : ComparisonData (P := P) (k := k) :=
  MM11MM12Symmetry.mm12

/-- `ComparisonData` packaging undotted upward MM12 (negative curl-death). -/
def mm12UpData : ComparisonData (P := P) (k := k) :=
  MM11MM12Symmetry.mm12Reverse

/-- `ComparisonData` packaging decorated downward MM12 (with explicit `-1` phase correction). -/
def mm12DecoratedDownData : ComparisonData (P := P) (k := k) :=
  MM11MM12Symmetry.mm12Decorated

/-- `ComparisonData` packaging decorated upward MM12 (with explicit `-1` phase correction). -/
def mm12DecoratedUpData : ComparisonData (P := P) (k := k) :=
  MM12PositiveDecorated.mm12PositiveDecorated

/-- `ComparisonData` packaging downward MM13 in the T1 chart (`R10Comparison`). -/
def mm13DownData {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    ComparisonData (P := P) (k := k) :=
  .ofMaps (R10.downComparisonChain X hab false) (R10.downComparisonChain X hab true)

/-- `ComparisonData` packaging upward MM13 in the T1 chart (`R10Comparison`). -/
def mm13UpData {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    ComparisonData (P := P) (k := k) :=
  .ofMaps (R10.upComparisonChain X hab false) (R10.upComparisonChain X hab true)

/-- Downward MM13 holds with exact chain-map equality. -/
theorem mm13Down_holds {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    (mm13DownData (P := P) (k := k) X hab).Holds :=
  .of_eq (R10.downComparisonChain_eq X hab)

/-- Upward MM13 holds with exact chain-map equality. -/
theorem mm13Up_holds {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    (mm13UpData (P := P) (k := k) X hab).Holds :=
  .of_eq (R10.upComparisonChain_eq X hab)

/-- `ComparisonData` packaging downward MM14 (circle-bearing R2 birth across `planarCutIso`). -/
def mm14DownData (parallel : Bool) : ComparisonData (P := P) (k := k) :=
  .ofMaps
    ((MM14.down (P := P) (k := k) parallel false).map MM14.Event.map ≫
      (MM14.planarCutIso parallel).hom)
    ((MM14.down parallel true).map MM14.Event.map)

/-- `ComparisonData` packaging upward MM14 (circle-bearing R2 death across `planarCutIso`). -/
def mm14UpData (parallel : Bool) : ComparisonData (P := P) (k := k) :=
  .ofMaps
    ((MM14.planarCutIso (P := P) (k := k) parallel).hom ≫
      (MM14.up parallel true).map MM14.Event.map)
    ((MM14.up parallel false).map MM14.Event.map)

/-- `ComparisonData` packaging the MM14 endpoint comparison (`planarCutIso` vs
`endpointComparison`). -/
def mm14EndpointData (parallel : Bool) : ComparisonData (P := P) (k := k) :=
  .ofMaps (MM14.planarCutIso (P := P) (k := k) parallel).hom (MM14.endpointComparison parallel).hom

/-- Downward MM14 holds with scalar `+1` for both parallel and antiparallel alignments. -/
theorem mm14Down_holds (parallel : Bool) : (mm14DownData (P := P) (k := k) parallel).Holds :=
  (MM14.planarCut_eventComparison parallel).1

/-- Upward MM14 holds with scalar `+1` for both parallel and antiparallel alignments. -/
theorem mm14Up_holds (parallel : Bool) : (mm14UpData (P := P) (k := k) parallel).Holds :=
  (MM14.planarCut_eventComparison parallel).2

/-- The MM14 endpoint comparison holds with scalar `+1`. -/
theorem mm14Endpoint_holds (parallel : Bool) :
    (mm14EndpointData (P := P) (k := k) parallel).Holds :=
  MM14.planarCut_homotopic_endpointComparison parallel

/-- Downward MM14 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm14Down_orbit (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm14DownData parallel) d) : d.Holds :=
  o.holds (mm14Down_holds parallel)

/-- Upward MM14 propagates throughout its constructed algebraic `SymmetryOrbit`. -/
theorem mm14Up_orbit (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm14UpData parallel) d) : d.Holds :=
  o.holds (mm14Up_holds parallel)

/-- Downward MM14 placed in any one-hole `DiagramContext` yields chain-homotopic maps. -/
theorem mm14Down_inContext {C : Type} (H : DiagramContext P k Unit C) (parallel : Bool) :
    Cx.Homotopic
      (H.map (X := .flat MM14.birthSource) (Y := MM14.bigon parallel true)
        ((MM14.down parallel false).map MM14.Event.map ≫ (MM14.planarCutIso parallel).hom))
      (H.map (X := .flat MM14.birthSource) (Y := MM14.bigon parallel true)
        ((MM14.down parallel true).map MM14.Event.map)) :=
  H.map_homotopic (mm14Down_holds parallel)

/-- Upward MM14 placed in any one-hole `DiagramContext` yields chain-homotopic maps. -/
theorem mm14Up_inContext {C : Type} (H : DiagramContext P k Unit C) (parallel : Bool) :
    Cx.Homotopic
      (H.map (X := MM14.bigon parallel false) (Y := .flat MM14.deathTarget)
        ((MM14.planarCutIso parallel).hom ≫ (MM14.up parallel true).map MM14.Event.map))
      (H.map (X := MM14.bigon parallel false) (Y := .flat MM14.deathTarget)
        ((MM14.up parallel false).map MM14.Event.map)) :=
  H.map_homotopic (mm14Up_holds parallel)

/-- Downward MM14 placed in any one-hole `DiagramContext` preserves reduced Hom homology. -/
theorem mm14Down_context_mapFrom_eq {C : Type} (H : DiagramContext P k Unit C)
    (vacuum : Cx (FoamCat P k C)) (parallel : Bool) :
    FoamCat.Reduced.mapFrom vacuum
        (H.map (X := .flat MM14.birthSource) (Y := MM14.bigon parallel true)
          ((MM14.down parallel false).map MM14.Event.map ≫ (MM14.planarCutIso parallel).hom)) =
      FoamCat.Reduced.mapFrom vacuum
        (H.map (X := .flat MM14.birthSource) (Y := MM14.bigon parallel true)
          ((MM14.down parallel true).map MM14.Event.map)) :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (mm14Down_inContext H parallel)

/-- Upward MM14 placed in any one-hole `DiagramContext` preserves reduced Hom homology. -/
theorem mm14Up_context_mapFrom_eq {C : Type} (H : DiagramContext P k Unit C)
    (vacuum : Cx (FoamCat P k C)) (parallel : Bool) :
    FoamCat.Reduced.mapFrom vacuum
        (H.map (X := MM14.bigon parallel false) (Y := .flat MM14.deathTarget)
          ((MM14.planarCutIso parallel).hom ≫ (MM14.up parallel true).map MM14.Event.map)) =
      FoamCat.Reduced.mapFrom vacuum
        (H.map (X := MM14.bigon parallel false) (Y := .flat MM14.deathTarget)
          ((MM14.up parallel false).map MM14.Event.map)) :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (mm14Up_inContext H parallel)

/-- Signed evaluator comparison for any orbit member of downward MM14 yields a chain homotopy. -/
theorem mm14Down_signedEval_homotopic (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm14DownData parallel) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm14Down_holds parallel) o source target h

/-- Signed evaluator comparison for any orbit member of upward MM14 yields a chain homotopy. -/
theorem mm14Up_signedEval_homotopic (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm14UpData parallel) d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (mm14Up_holds parallel) o source target h

/-- Signed evaluator comparison for any orbit member of downward MM14 preserves reduced Hom
homology. -/
theorem mm14Down_signedEval_mapFrom_eq (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm14DownData parallel) d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm14Down_holds parallel) o vacuum source target h

/-- Signed evaluator comparison for any orbit member of upward MM14 preserves reduced Hom
homology. -/
theorem mm14Up_signedEval_mapFrom_eq (parallel : Bool) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit (mm14UpData parallel) d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (mm14Up_holds parallel) o vacuum source target h

/-- `ComparisonData` packaging full placed MM15 movie cubes (`beforeClip` vs `afterClip`). -/
def mm15Data (negativeFirst : Bool) : ComparisonData (P := P) (k := k) :=
  .ofMaps (MM15.beforeClip (P := P) (k := k) negativeFirst) (MM15.afterClip negativeFirst)

/-- `ComparisonData` packaging reduced placed MM15 maps on `survivorCube`. -/
def mm15ReducedData (negativeFirst : Bool) : ComparisonData (P := P) (k := k) :=
  .ofMaps (MM15.placedReducedBefore (P := P) (k := k) negativeFirst)
    (MM15.placedReducedAfter negativeFirst)

/-- `ComparisonData` packaging dual Figure 7 inclusion-side MM15 maps. -/
def mm15Figure7Data (negativeFirst : Bool) : ComparisonData (P := P) (k := k) :=
  .ofMaps (MM15.placedFigure7Before (P := P) (k := k) negativeFirst)
    (MM15.placedFigure7After negativeFirst)

/-- Full placed MM15 holds with scalar `+1` for both crossing orders. -/
theorem mm15_holds (negativeFirst : Bool) : (mm15Data (P := P) (k := k) negativeFirst).Holds :=
  MM15.mm15_homotopic negativeFirst

/-- Reduced placed MM15 holds with exact chain-map equality. -/
theorem mm15Reduced_holds (negativeFirst : Bool) :
    (mm15ReducedData (P := P) (k := k) negativeFirst).Holds :=
  .of_eq (MM15.placedReduced_eq negativeFirst).symm

/-- Dual Figure 7 placed MM15 holds with exact chain-map equality. -/
theorem mm15Figure7_holds (negativeFirst : Bool) :
    (mm15Figure7Data (P := P) (k := k) negativeFirst).Holds :=
  .of_eq (MM15.placedFigure7_eq negativeFirst)

/-! ### Section 4: Complete 15-move inductive `CarterSaitoMove` catalog (`MM1–MM15`) -/

/-- Complete inductive catalog of all 15 proved Carter–Saito movie moves (`MM1–MM15`) in the
shaded `gl(2)` foam category (Bar-Natan §8.3, ETW Lemmas 4.12–4.18, F l.1272–1354). -/
inductive CarterSaitoMove (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] : Type 1
  /-- MM1: strand-side R1 curl insertion then removal (`positive : Bool`). -/
  | mm1 (positive : Bool) : CarterSaitoMove P k
  /-- MM2: curl-side R1 removal then insertion (`positive : Bool`). -/
  | mm2 (positive : Bool) : CarterSaitoMove P k
  /-- MM3: matching-side R2 insertion then removal (`parallel : Bool`). -/
  | mm3 (parallel : Bool) : CarterSaitoMove P k
  /-- MM4: bigon-side R2 removal then insertion (`parallel : Bool`). -/
  | mm4 (parallel : Bool) : CarterSaitoMove P k
  /-- MM5 (uniform signs): R3 followed by its inverse (`positive startLeft : Bool`). -/
  | mm5Uniform (positive startLeft : Bool) : CarterSaitoMove P k
  /-- MM5 (mixed signs): mixed R3 followed by its inverse (`startLeft p q : Bool`). -/
  | mm5Mixed (startLeft p q : Bool) : CarterSaitoMove P k
  /-- MM6: R2 + R3 tangency slide (`forward : Bool`, ETW Lemma 4.12). -/
  | mm6 (forward : Bool) : CarterSaitoMove P k
  /-- MM7: two R1 insertions and bent R2 cancellation (`forward : Bool`). -/
  | mm7 (forward : Bool) : CarterSaitoMove P k
  /-- MM8 (strand-to-curl chart): direct R1 vs R2+R1+R3+R2 (ETW Lemma 4.14). -/
  | mm8Strand : CarterSaitoMove P k
  /-- MM8 (physical `s < 0` vs `s > 0` chart, `forward : Bool`). -/
  | mm8Physical (forward : Bool) : CarterSaitoMove P k
  /-- MM9: overlapping parallel R2 expansion and contraction (`forward : Bool`). -/
  | mm9 (forward : Bool) : CarterSaitoMove P k
  /-- MM10 (word chart): four-strand tetrahedron move (`forward : Bool`, ETW Lemma 4.16). -/
  | mm10Word (forward : Bool) : CarterSaitoMove P k
  /-- MM10 (placed clip chart): assembled 4-step `MM10Clip` clips (`forward : Bool`). -/
  | mm10Clip (forward : Bool) : CarterSaitoMove P k
  /-- MM11 (downward): birth followed by merging saddle on any foam `X` and arc `a`. -/
  | mm11Down {C : Type} (X : FoamCat P k C) (a : X.E) : CarterSaitoMove P k
  /-- MM11 (upward): splitting saddle followed by death on any foam `X` and arc `a`. -/
  | mm11Up {C : Type} (X : FoamCat P k C) (a : X.E) : CarterSaitoMove P k
  /-- MM12 (undotted downward): positive birth-curl comparison. -/
  | mm12Down : CarterSaitoMove P k
  /-- MM12 (undotted upward): negative curl-death comparison. -/
  | mm12Up : CarterSaitoMove P k
  /-- MM12 (decorated downward): negative decorated birth comparison with `-1` correction. -/
  | mm12DecoratedDown : CarterSaitoMove P k
  /-- MM12 (decorated upward): positive decorated death comparison with `-1` correction. -/
  | mm12DecoratedUp : CarterSaitoMove P k
  /-- MM13 (downward): T1-chart birth/saddle-crossing comparison (`R10Comparison`). -/
  | mm13Down {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) : CarterSaitoMove P k
  /-- MM13 (upward): reverse T1-chart crossing-split/death comparison. -/
  | mm13Up {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) : CarterSaitoMove P k
  /-- MM14 (downward): circle-bearing R2 birth comparison across `planarCutIso`. -/
  | mm14Down (parallel : Bool) : CarterSaitoMove P k
  /-- MM14 (upward): circle-bearing R2 death comparison across `planarCutIso`. -/
  | mm14Up (parallel : Bool) : CarterSaitoMove P k
  /-- MM14 (endpoint comparison): `planarCutIso` vs R2-induced `endpointComparison`. -/
  | mm14Endpoint (parallel : Bool) : CarterSaitoMove P k
  /-- MM15 (full placed movie cubes): before-braid vs after-braid saddle. -/
  | mm15 (negativeFirst : Bool) : CarterSaitoMove P k
  /-- MM15 (reduced cone on `survivorCube`, `negativeFirst : Bool`). -/
  | mm15Reduced (negativeFirst : Bool) : CarterSaitoMove P k
  /-- MM15 (dual Figure 7 inclusion side, `negativeFirst : Bool`). -/
  | mm15Figure7 (negativeFirst : Bool) : CarterSaitoMove P k

namespace CarterSaitoMove

/-- The concrete endpoints and chain maps associated to each cataloged Carter–Saito move. -/
def data : CarterSaitoMove P k → ComparisonData (P := P) (k := k)
  | .mm1 positive => mm1Data positive
  | .mm2 positive => mm2Data positive
  | .mm3 parallel => mm3Data parallel
  | .mm4 parallel => mm4Data parallel
  | .mm5Uniform positive startLeft => mm5UniformData positive startLeft
  | .mm5Mixed startLeft p q => mm5MixedData startLeft p q
  | .mm6 forward => mm6Data forward
  | .mm7 forward => mm7Data forward
  | .mm8Strand => mm8StrandData
  | .mm8Physical forward => mm8PhysicalData forward
  | .mm9 forward => mm9Data forward
  | .mm10Word forward => mm10WordData forward
  | .mm10Clip forward => mm10ClipData forward
  | .mm11Down X a => mm11DownData X a
  | .mm11Up X a => mm11UpData X a
  | .mm12Down => mm12DownData
  | .mm12Up => mm12UpData
  | .mm12DecoratedDown => mm12DecoratedDownData
  | .mm12DecoratedUp => mm12DecoratedUpData
  | .mm13Down X hab => mm13DownData X hab
  | .mm13Up X hab => mm13UpData X hab
  | .mm14Down parallel => mm14DownData parallel
  | .mm14Up parallel => mm14UpData parallel
  | .mm14Endpoint parallel => mm14EndpointData parallel
  | .mm15 negativeFirst => mm15Data negativeFirst
  | .mm15Reduced negativeFirst => mm15ReducedData negativeFirst
  | .mm15Figure7 negativeFirst => mm15Figure7Data negativeFirst

/-- **Unified 15-move Carter–Saito theorem (K.4):** Every cataloged Carter–Saito move
`MM1–MM15` holds as an honest chain homotopy with scalar `+1` whenever `algebraMap k R`
is injective (only `MM6` and `MM10` use injectivity). -/
theorem holds (hinj : Function.Injective (algebraMap k R)) (m : CarterSaitoMove P k) :
    m.data.Holds := by
  cases m with
  | mm1 positive => exact mm1_holds positive
  | mm2 positive => exact mm2_holds positive
  | mm3 parallel => exact mm3_holds parallel
  | mm4 parallel => exact mm4_holds parallel
  | mm5Uniform positive startLeft => exact mm5Uniform_holds positive startLeft
  | mm5Mixed startLeft p q => exact mm5Mixed_holds startLeft p q
  | mm6 forward => exact mm6_holds hinj forward
  | mm7 forward => exact mm7_holds forward
  | mm8Strand => exact mm8Strand_holds
  | mm8Physical forward => exact mm8Physical_holds forward
  | mm9 forward => exact mm9_holds forward
  | mm10Word forward => exact mm10Word_holds hinj forward
  | mm10Clip forward => exact mm10Clip_holds hinj forward
  | mm11Down X a => exact mm11Down_holds X a
  | mm11Up X a => exact mm11Up_holds X a
  | mm12Down => exact MM12.homotopic
  | mm12Up => exact MM12.reverseHomotopic
  | mm12DecoratedDown => exact .of_eq MM12Decorated.map_left_eq_corrected_right
  | mm12DecoratedUp => exact .of_eq MM12PositiveDecorated.map_left_eq_corrected_right
  | mm13Down X hab => exact mm13Down_holds X hab
  | mm13Up X hab => exact mm13Up_holds X hab
  | mm14Down parallel => exact mm14Down_holds parallel
  | mm14Up parallel => exact mm14Up_holds parallel
  | mm14Endpoint parallel => exact mm14Endpoint_holds parallel
  | mm15 negativeFirst => exact mm15_holds negativeFirst
  | mm15Reduced negativeFirst => exact mm15Reduced_holds negativeFirst
  | mm15Figure7 negativeFirst => exact mm15Figure7_holds negativeFirst

/-- Integral (`k = ℤ`) specialization of the unified 15-move Carter–Saito theorem
over any characteristic-zero pigment ring `R`. -/
theorem holds_int [CharZero R] (m : CarterSaitoMove P ℤ) : m.data.Holds :=
  m.holds Int.cast_injective

/-- Every member of the constructed algebraic `SymmetryOrbit` of any cataloged move `MM1–MM15`
holds with scalar `+1`. -/
theorem orbit_holds (hinj : Function.Injective (algebraMap k R)) (m : CarterSaitoMove P k)
    {d : ComparisonData (P := P) (k := k)} (o : SymmetryOrbit m.data d) : d.Holds :=
  o.holds (m.holds hinj)

/-- Unified `SignedEvaluatorComparison` dispatcher: any pair of signed readings compared in an
endpoint chart to an orbit member of any cataloged move `MM1–MM15` is chain homotopic. -/
theorem signedEval_homotopic (hinj : Function.Injective (algebraMap k R))
    (m : CarterSaitoMove P k) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit m.data d)
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison_orbit_signedEval_homotopic (m.holds hinj) o source target h

/-- Unified reduced-Hom invariance dispatcher: any pair of signed readings compared in an
endpoint chart to an orbit member of any cataloged move `MM1–MM15` induces identical linear maps
on reduced Hom homology out of any vacuum complex. -/
theorem signedEval_mapFrom_eq (hinj : Function.Injective (algebraMap k R))
    (m : CarterSaitoMove P k) {d : ComparisonData (P := P) (k := k)}
    (o : SymmetryOrbit m.data d) (vacuum : Cx (FoamCat P k d.boundary))
    {K L : Cx (FoamCat P k d.boundary)} (source : K ≅ d.source) (target : L ≅ d.target)
    {readLeft readRight : K ⟶ L}
    (h : SignedEvaluatorComparison source target readLeft readRight d.left d.right Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum readLeft = FoamCat.Reduced.mapFrom vacuum readRight :=
  comparison_orbit_signedEval_mapFrom_eq (m.holds hinj) o vacuum source target h

/-- Unified closed link-homology invariance dispatcher for `FramedMovie.mapLinkHomology`. -/
theorem signedEval_linkHomology_eq (hinj : Function.Injective (algebraMap k R))
    {Label : Type} {T : ExoticS4.Movie.LocalTemplates P k Label}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      ExoticS4.Movie.TemplateEvent T D E → (D.complex ⟶ E.complex))
    {B : ExoticS4.Movie.DiagramBoundary Empty}
    {D E : ExoticS4.Movie.FramedDiagram P k B}
    {film film' : ExoticS4.Movie.FramedMovie T D E}
    (m : CarterSaitoMove P k)
    {U V : Cx (FoamCat P k Empty)} {refLeft refRight : U ⟶ V}
    (o : SymmetryOrbit m.data (.ofMaps refLeft refRight))
    (source : D.diagram.complex ≅ U) (target : E.diagram.complex ≅ V)
    (h : SignedEvaluatorComparison source target
      (film.rawMap eventMap) (film'.rawMap eventMap) refLeft refRight Cx.Homotopic) :
    film.mapLinkHomology eventMap = film'.mapLinkHomology eventMap :=
  comparison_orbit_linkHomology_eq eventMap (m.holds hinj) o source target h

end CarterSaitoMove

end ExoticS4.Gl2.Tangle.Movie.CarterSaito

/-! ### Section 5: `SignedSphericalMovies` local-move bridge -/

namespace ExoticS4.Movie

open CategoryTheory Gl2.Tangle
open ExoticS4.Gl2.Tangle.Movie.CarterSaito

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

/-- Witness identifying a local pair of evaluated movie maps with an algebraic symmetry orbit
member of one of the 15 proved Carter–Saito moves `MM1–MM15` in a common endpoint chart
(F l.582–605, 1272–1302). -/
structure CarterSaitoChartComparison {Port : Type} {K L : Cx (FoamCat P k Port)}
    (readLeft readRight : K ⟶ L) where
  /-- The cataloged Carter–Saito move (`MM1–MM15`) realized by this local comparison. -/
  move : CarterSaitoMove P k
  /-- The common source complex in the orbit chart. -/
  chartSource : Cx (FoamCat P k Port)
  /-- The common target complex in the orbit chart. -/
  chartTarget : Cx (FoamCat P k Port)
  /-- The left reference chain map in the orbit chart. -/
  refLeft : chartSource ⟶ chartTarget
  /-- The right reference chain map in the orbit chart. -/
  refRight : chartSource ⟶ chartTarget
  /-- Constructed algebraic symmetry orbit connecting `move.data` to the chart references. -/
  orbit : Gl2.Tangle.Movie.SymmetryOrbit move.data
    (Gl2.Tangle.Movie.ComparisonData.ofMaps refLeft refRight)
  /-- Endpoint isomorphism transporting the evaluated source complex into the chart. -/
  sourceIso : K ≅ chartSource
  /-- Endpoint isomorphism transporting the evaluated target complex into the chart. -/
  targetIso : L ≅ chartTarget
  /-- Independent signed evaluator comparisons of both clips in the common chart. -/
  comparison : Gl2.Tangle.Movie.SignedEvaluatorComparison sourceIso targetIso
    readLeft readRight refLeft refRight Cx.Homotopic

namespace CarterSaitoChartComparison

/-- A `CarterSaitoChartComparison` witness directly yields a signed chain homotopy. -/
theorem homotopic {Port : Type} {K L : Cx (FoamCat P k Port)} {readLeft readRight : K ⟶ L}
    (c : CarterSaitoChartComparison readLeft readRight)
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic readLeft readRight :=
  c.move.signedEval_homotopic hinj c.orbit c.sourceIso c.targetIso c.comparison

/-- Integral (`k = ℤ`) specialization of `CarterSaitoChartComparison.homotopic`. -/
theorem homotopic_int [CharZero R] {Port : Type} {K L : Cx (FoamCat P ℤ Port)}
    {readLeft readRight : K ⟶ L}
    (c : CarterSaitoChartComparison readLeft readRight) :
    Cx.Homotopic readLeft readRight :=
  c.homotopic Int.cast_injective

end CarterSaitoChartComparison

namespace SphericalLocalMove

variable {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {D E : FramedDiagram P k B} {m n : FramedMovie T D E}

/-- A `CarterSaitoChartComparison` on the local clips of a `SphericalLocalMove` descends to a
chain homotopy on the full closed framed movies. -/
theorem homotopic_of_carterSaitoChart (S : SphericalLocalMove m n)
    {eventMap : ∀ {C : Type} {X Y : Diagram P k C},
      TemplateEvent T X Y → (X.complex ⟶ Y.complex)}
    (hinj : Function.Injective (algebraMap k R))
    (c : CarterSaitoChartComparison (S.left.map eventMap) (S.right.map eventMap)) :
    Cx.Homotopic (m.rawMap eventMap) (n.rawMap eventMap) :=
  S.homotopic (c.homotopic hinj)

end SphericalLocalMove

namespace SignedSphericalMovies

variable {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k B}

/-- A recut generator is distinct from a sweep-around move. -/
theorem recut_ne_sweepAround : SphericalMove.recut ≠ .sweepAround :=
  fun h => nomatch h

/-- A Reidemeister generator is distinct from a sweep-around move. -/
theorem reidemeister_ne_sweepAround : SphericalMove.reidemeister ≠ .sweepAround :=
  fun h => nomatch h

/-- A Carter–Saito generator is distinct from a sweep-around move. -/
theorem carterSaito_ne_sweepAround : SphericalMove.carterSaito ≠ .sweepAround :=
  fun h => nomatch h

/-- Construct a `SignedSphericalMovies` instance by discharging every `.carterSaito` move
directly against the unified 15-move `CarterSaitoMove` catalog (`MM1–MM15`), leaving only
`recut`, `reidemeister`, and `sweepAround` comparisons (F l.582–605, 1272–1302). -/
def ofCarterSaitoCatalog (G : SphericalMovieGeometry T B realizesLink)
    (evaluator : T.SignedEvaluator)
    (hinj : Function.Injective (algebraMap k R))
    (recut : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .recut m n),
      let S := G.localMove recut_ne_sweepAround h
      Cx.Homotopic (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator)))
    (reidemeister : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .reidemeister m n),
      let S := G.localMove reidemeister_ne_sweepAround h
      Cx.Homotopic (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator)))
    (carterSaito : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .carterSaito m n),
      let S := G.localMove carterSaito_ne_sweepAround h
      Nonempty (CarterSaitoChartComparison
        (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator))))
    (sweepAround : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q}, G.move .sweepAround m n →
      Nonempty (SphericalSweepComparison
        (LocalTemplates.SignedEvaluator.eventMap evaluator) (G.film m) (G.film n))) :
    SignedSphericalMovies G where
  evaluator := evaluator
  localComparison := fun {ℓ ℓ' q kind m n} notSweep h => by
    cases kind with
    | recut => exact recut h
    | reidemeister => exact reidemeister h
    | carterSaito =>
      obtain ⟨c⟩ := carterSaito h
      exact c.homotopic hinj
    | sweepAround => exact (notSweep rfl).elim
  sweepAround := sweepAround

/-- Integral (`k = ℤ`, `[CharZero R]`) specialization of `ofCarterSaitoCatalog`, discharging
`algebraMap ℤ R` injectivity automatically via `Int.cast_injective`. -/
def ofCarterSaitoCatalogInt [CharZero R]
    {T : LocalTemplates P ℤ Label} {B : DiagramBoundary Empty}
    {realizesLink : SphericalLinkRealization P ℤ B}
    (G : SphericalMovieGeometry T B realizesLink)
    (evaluator : T.SignedEvaluator)
    (recut : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .recut m n),
      let S := G.localMove recut_ne_sweepAround h
      Cx.Homotopic (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator)))
    (reidemeister : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .reidemeister m n),
      let S := G.localMove reidemeister_ne_sweepAround h
      Cx.Homotopic (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator)))
    (carterSaito : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .carterSaito m n),
      let S := G.localMove carterSaito_ne_sweepAround h
      Nonempty (CarterSaitoChartComparison
        (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator))))
    (sweepAround : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q}, G.move .sweepAround m n →
      Nonempty (SphericalSweepComparison
        (LocalTemplates.SignedEvaluator.eventMap evaluator) (G.film m) (G.film n))) :
    SignedSphericalMovies G :=
  ofCarterSaitoCatalog G evaluator Int.cast_injective recut reidemeister carterSaito sweepAround

/-- Isotopic spherical cobordisms induce identical linear maps on link homology for any
`SignedSphericalMovies` built via `ofCarterSaitoCatalog`. -/
theorem ofCarterSaitoCatalog_mapCobordism_eq_of_isotopic
    (G : SphericalMovieGeometry T B realizesLink)
    (evaluator : T.SignedEvaluator)
    (hinj : Function.Injective (algebraMap k R))
    (recut : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .recut m n),
      let S := G.localMove recut_ne_sweepAround h
      Cx.Homotopic (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator)))
    (reidemeister : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .reidemeister m n),
      let S := G.localMove reidemeister_ne_sweepAround h
      Cx.Homotopic (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator)))
    (carterSaito : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q} (h : G.move .carterSaito m n),
      let S := G.localMove carterSaito_ne_sweepAround h
      Nonempty (CarterSaitoChartComparison
        (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
        (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator))))
    (sweepAround : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q}, G.move .sweepAround m n →
      Nonempty (SphericalSweepComparison
        (LocalTemplates.SignedEvaluator.eventMap evaluator) (G.film m) (G.film n)))
    {ℓ ℓ' : FramedLink} {S S' : SphericalCobordism ℓ ℓ'} (h : S.Isotopic S') :
    (ofCarterSaitoCatalog G evaluator hinj recut reidemeister carterSaito
      sweepAround).mapCobordism S =
    (ofCarterSaitoCatalog G evaluator hinj recut reidemeister carterSaito
      sweepAround).mapCobordism S' :=
  SignedSphericalMovies.mapCobordism_eq_of_isotopic _ h

end SignedSphericalMovies

end ExoticS4.Movie
