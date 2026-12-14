module

public import ExoticS4.Lib.Annular.IntermediateStringCuts
public import ExoticS4.Lib.Gluing.ExteriorSubstitution
public import ExoticS4.Lib.Gluing.FramedExteriorCutLevels

/-!
# Shared cut levels on marked exterior substitutions

For a fixed lifted link, retain its actual aperture flags and the exteriors to
which they map. The flag has the discrete topology in each string degree and
the collar coordinate can vary in a parameter space. We apply the cut resolution
after shrinking the inputs to their physical centers (F 378–426, 831–854).
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory Opposite Set TopologicalSpace
open Annular.IntermediateStringCuts Annular.MeridionalCut
open scoped Simplicial

namespace ExteriorCutLevels

/-- A continuous parameter independent of the discrete substitution flag
(F 399–426, 831–854). -/
abbrev parameterizedFlags (P : TopCat.{0}) (E : SSet.{0}) : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (P × TopCat.discrete.obj (E.obj n))
  map f := TopCat.ofHom ⟨fun z => (z.1, E.map f z.2),
    continuous_fst.prodMk ((TopCat.discrete.map (E.map f)).hom.continuous.comp continuous_snd)⟩
  map_id n := by
    ext z : 1
    exact Prod.ext rfl (congrArg (fun f : E.obj n ⟶ E.obj n => f z.2) (E.map_id n))
  map_comp f g := by
    ext z : 1
    exact Prod.ext rfl (congrArg (fun u : E.obj _ ⟶ E.obj _ => u z.2) (E.map_comp f g))

/-- Keep the continuous parameter while applying the given simplicial map
on flags (F 354–374, 831–854). -/
def parameterizedFlagsMap (P : TopCat.{0}) {E E' : SSet.{0}} (f : E ⟶ E') :
    parameterizedFlags P E ⟶ parameterizedFlags P E' where
  app n := TopCat.ofHom ⟨fun z => (z.1, f.app n z.2),
    continuous_fst.prodMk ((TopCat.discrete.map (f.app n)).hom.continuous.comp continuous_snd)⟩
  naturality n m g := by
    ext z : 1
    exact Prod.ext rfl (congrArg (fun u : E.obj n ⟶ E'.obj m => u z.2) (f.naturality g))

/-- A map of parameter spaces, for instance the inclusion of a union of
faces of one simplex, keeps the same substitution flag (F 399–426,
831–854). -/
def reparameterizeFlags {P' P : TopCat.{0}} (g : P' ⟶ P) (E : SSet.{0}) :
    parameterizedFlags P' E ⟶ parameterizedFlags P E where
  app n := TopCat.ofHom ⟨fun z => (g z.1, z.2),
    (g.hom.continuous.comp continuous_fst).prodMk continuous_snd⟩
  naturality _ _ _ := by ext z : 1; rfl

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {P : TopCat.{0}}
  {E : SSet.{0}} (charts : E _⦋0⦌ → List (CutTangle.InputChart o cut))

/-- The charts at both ends of an exterior arrow, including the charts
of its source when some inputs disappear under substitution (F 354–368,
378–401). -/
def arrowCharts (a : E _⦋1⦌) : List (CutTangle.InputChart o cut) :=
  charts (E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op a) ++
    charts (E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op a)

/-- The origin of the physical chart is the center of the infinitesimal
input in the face (F 378–401). -/
def inputCenter (c : CutTangle.InputChart o cut) : cut.Face :=
  c.point ⟨0, by simp⟩

/-- Intersect the transverse opens with the conditions of missing all
physical input centers at both ends of the arrow (F 378–426). -/
def exteriorLevelOpen (height : C(P × cut.Face, ℝ))
    (U : E _⦋1⦌ → ℝ → Opens P) (t : ℝ) :
    Opens (parameterizedFlags P E _⦋1⦌) where
  carrier := ⋃ a : TopCat.discrete.obj (E _⦋1⦌),
    ((U a t : Set P) ∩ ⋂ c ∈ arrowCharts charts a, {p | height (p, inputCenter c) ≠ t}) ×ˢ {a}
  is_open' := isOpen_iUnion fun a => ((U a t).isOpen.inter
    ((arrowCharts charts a).finite_toSet.isOpen_biInter fun _ _ =>
      isOpen_ne_fun (height.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const)).prod (isOpen_discrete _)

/-- At a fixed arrow the level satisfies the transverse condition and misses
the centers in its two lists of charts (F 378–401). -/
theorem mem_exteriorLevelOpen (height : C(P × cut.Face, ℝ))
    (U : E _⦋1⦌ → ℝ → Opens P) (t : ℝ)
    (pa : parameterizedFlags P E _⦋1⦌) :
    pa ∈ exteriorLevelOpen charts height U t ↔
      pa.1 ∈ U pa.2 t ∧ ∀ c ∈ arrowCharts charts pa.2, height (pa.1, inputCenter c) ≠ t := by
  change (pa.1, pa.2) ∈ ⋃ a : TopCat.discrete.obj (E _⦋1⦌),
    ((U a t : Set P) ∩ ⋂ c ∈ arrowCharts charts a, {p | height (p, inputCenter c) ≠ t}) ×ˢ {a} ↔ _
  simp only [mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨pa.2, h, rfl⟩⟩

/-- Passing from transverse levels to levels missing the input centers
preserves openness and density at each parameter of an exterior arrow
(F 378–401). -/
theorem open_dense_exteriorLevels (height : C(P × cut.Face, ℝ))
    (U : E _⦋1⦌ → ℝ → Opens P)
    (ho : ∀ a p, IsOpen {t | p ∈ U a t}) (hd : ∀ a p, Dense {t | p ∈ U a t})
    (pa : parameterizedFlags P E _⦋1⦌) :
    IsOpen {t | pa ∈ exteriorLevelOpen charts height U t} ∧
      Dense {t | pa ∈ exteriorLevelOpen charts height U t} := by
  let clear (c : CutTangle.InputChart o cut) : Set ℝ := {height (pa.1, inputCenter c)}ᶜ
  have hopen : ∀ c, IsOpen (clear c) := fun _ => isOpen_compl_singleton
  have hdense : ∀ c, Dense (clear c) := fun _ => dense_compl_singleton _
  have hset : {t | pa ∈ exteriorLevelOpen charts height U t} =
      {t | pa.1 ∈ U pa.2 t} ∩ ⋂ c ∈ arrowCharts charts pa.2, clear c := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, clear, mem_compl_iff, mem_singleton_iff,
      mem_exteriorLevelOpen charts, ne_comm]
  rw [hset]
  have hclear := (arrowCharts charts pa.2).finite_toSet.isOpen_biInter (fun c _ => hopen c)
  exact ⟨(ho pa.2 pa.1).inter hclear, (hd pa.2 pa.1).inter_of_isOpen_right
    (dense_biInter_of_isOpen (fun c _ => hopen c) (arrowCharts charts pa.2).finite_toSet.countable
      (fun c _ => hdense c)) hclear⟩

/-- The finite flag has a level shared by its arrows, including the
composite and both adjacent arrows of a flag with one intermediate object.
The level lies in the chosen collar interval (F 399–426, 831–854). -/
theorem exists_exteriorSharedLevel (height : C(P × cut.Face, ℝ))
    (U : E _⦋1⦌ → ℝ → Opens P)
    (ho : ∀ a p, IsOpen {t | p ∈ U a t}) (hd : ∀ a p, Dense {t | p ∈ U a t})
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) (n : SimplexCategoryᵒᵖ)
    (x : (parameterizedFlags P E).obj n) :
    ∃ t, x ∈ sharedOpen _ (restrictLevels (exteriorLevelOpen charts height U) J) n t := by
  obtain ⟨t, ht, hx⟩ := exists_sharedLevel _ (exteriorLevelOpen charts height U)
    (fun a => (open_dense_exteriorLevels charts height U ho hd a).1)
    (fun a => (open_dense_exteriorLevels charts height U ho hd a).2) hJ hne n x
  exact ⟨t, mem_iInter.mpr fun e => by
    simpa only [restrictLevels, ite_eq_left ht] using mem_iInter.mp hx e⟩

/-- For a parameter simplex relative to its prescribed faces, the chains
with lists of valid levels compute the ordinary relative chains of the
same strings. The face parameter space uses the pulled-back levels
(F 399–426, 831–854). -/
theorem quasiIso_relativeParameterAugmentation (k : Type) [CommRing k] {P' : TopCat.{0}}
    (g : P' ⟶ P) (height : C(P × cut.Face, ℝ)) (U : E _⦋1⦌ → ℝ → Opens P)
    (ho : ∀ a p, IsOpen {t | p ∈ U a t}) (hd : ∀ a p, Dense {t | p ∈ U a t})
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) :
    let V := restrictLevels (exteriorLevelOpen charts height U) J
    QuasiIso (relativeSharedAugmentation
      (U₀ := fun t => Opens.comap ((reparameterizeFlags g E).app (op ⦋1⦌)).hom (V t))
      (V₀ := V) (reparameterizeFlags g E) (fun _ _ hx => hx) k) :=
  quasiIso_relativeSharedAugmentation_comap _ _
    (exists_exteriorSharedLevel charts height U ho hd hJ hne)

open scoped ContDiff

/-- For the compact strands of a given substitution arrow, take regular
levels before excluding the input centers (F 385–426). -/
def transverseLevelOpen {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ι : Type} [Finite ι] (K : ι → Set ℝ) (h : ι → Q × ℝ → ℝ)
    (hK : ∀ i, IsCompact (K i)) (hh : ∀ i, ContDiff ℝ ∞ (h i)) (t : ℝ) :
    Opens (TopCat.of Q) :=
  fixedLevelOpen (goodLevels univ K h (fun e : Empty => e.elim))
    (isOpen_goodLevels isOpen_univ hK hh (fun e => nomatch e)) t

/-- The ordered Čech resolution computes the chains of whole substitution
strings with compact smooth strand charts (F 385–426, 831–854).
The strand domains may vary from arrow to arrow. -/
theorem quasiIso_compactStrandAugmentation (k : Type) [CommRing k]
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ι : E _⦋1⦌ → Type} [∀ a, Finite (ι a)]
    (K : ∀ a, ι a → Set ℝ) (h : ∀ a, ι a → Q × ℝ → ℝ)
    (hK : ∀ a i, IsCompact (K a i)) (hh : ∀ a i, ContDiff ℝ ∞ (h a i))
    (height : C(Q × cut.Face, ℝ)) {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) :
    QuasiIso ((totalStrings k).map (sharedAugmentation (parameterizedFlags (TopCat.of Q) E)
      (restrictLevels (exteriorLevelOpen (P := TopCat.of Q) charts height
        (fun a => transverseLevelOpen (K a) (h a) (hK a) (hh a))) J) k)) := by
  let U (a : E _⦋1⦌) := transverseLevelOpen (K a) (h a) (hK a) (hh a)
  refine quasiIso_total_sharedAugmentation (parameterizedFlags (TopCat.of Q) E)
    (restrictLevels (exteriorLevelOpen (P := TopCat.of Q) charts height U) J) k
    (exists_exteriorSharedLevel (P := TopCat.of Q) charts height U ?_ ?_ hJ hne)
  · intro a p
    exact (isOpen_goodLevels isOpen_univ (hK a) (hh a) (center := fun e : Empty => e.elim)
      (fun e => nomatch e)).preimage (continuous_const (y := p) |>.prodMk continuous_id)
  · intro a p
    exact dense_chartLevels (hK a) (hh a) (center := fun e : Empty => e.elim) p

end ExteriorCutLevels

namespace CutTangle.Apertures

open ExteriorCutLevels
open scoped ContDiff

variable {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {t : CutTangle cut T}

/-- The existing aperture flags on the lifted link carry the charts of their
actual input balls. A chamber cut avoids their infinitesimal centers
(F 313–324, 378–401). -/
def flagCharts (a : (nerve (CutTangle.Apertures o t)) _⦋0⦌) :
    List (CutTangle.InputChart o cut) :=
  List.ofFn fun i => ((nerveEquiv a).ball i).toInputChart

/-- The ordered augmentation on flags of actual apertures of one lifted link
is a quasi-isomorphism for compact strand parametrizations with smooth height.
The level conditions use the same physical height for the strand plots
and input centers (F 354–374, 385–426, 831–854). -/
theorem quasiIso_flagAugmentation (k : Type) [CommRing k]
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {ι : (nerve (CutTangle.Apertures o t)) _⦋1⦌ → Type} [∀ a, Finite (ι a)]
    (K : ∀ a, ι a → Set ℝ) (plot : ∀ a, ι a → Q × ℝ → t.surface.carrier)
    (height : C(Q × cut.Face, ℝ)) (hK : ∀ a i, IsCompact (K a i))
    (hh : ∀ a i, ContDiff ℝ ∞ fun z => height (z.1, (plot a i z).val))
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) :
    QuasiIso ((totalStrings k).map
      (sharedAugmentation (parameterizedFlags (TopCat.of Q) (nerve (CutTangle.Apertures o t)))
        (restrictLevels (exteriorLevelOpen flagCharts height
          (fun a => transverseLevelOpen (K a)
            (fun i z => height (z.1, (plot a i z).val)) (hK a) (hh a))) J) k)) :=
  quasiIso_compactStrandAugmentation flagCharts k K _ hK hh height hJ hne

end CutTangle.Apertures

namespace FaceExteriorSubstitution

open ExteriorCutLevels

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
  (S : FaceExteriorSubstitution o cut T C obj) {P : TopCat.{0}}

/-- Use the original marked opening map, projected to its exterior, so
the simplicial restrictions are the ones in the exterior cocone (F 354–374,
831–854). -/
def openedExteriorFlags (t : CutTangle cut T) :
    parameterizedFlags P (nerve (CutTangle.Apertures o t)) ⟶
      parameterizedFlags P S.diagram.exteriors :=
  parameterizedFlagsMap P (S.opened t ≫ Limits.pullback.fst _ _)

/-- Pull back the same cuts along the marked opening of a physical link
(F 354–374, 831–854). -/
def openedLevelOpen (t : CutTangle cut T)
    (V : ℝ → Opens (parameterizedFlags P S.diagram.exteriors _⦋1⦌))
    (l : ℝ) : Opens (parameterizedFlags P (nerve (CutTangle.Apertures o t)) _⦋1⦌) :=
  Opens.comap ((S.openedExteriorFlags (P := P) t).app (op ⦋1⦌)).hom (V l)

/-- Resolve exterior chains relative to the marked opening flag, pulling the
admissible lists back along the original opening map. A shared exterior
level works on the marked flag and every one of its faces (F 354–374,
399–426, 831–854). -/
theorem quasiIso_relativeOpenedAugmentation (t : CutTangle cut T)
    (height : C(P × cut.Face, ℝ)) (U : S.diagram.exteriors _⦋1⦌ → ℝ → Opens P)
    (ho : ∀ a p, IsOpen {l | p ∈ U a l}) (hd : ∀ a p, Dense {l | p ∈ U a l})
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) :
    let V := restrictLevels (exteriorLevelOpen S.charts height U) J
    QuasiIso (relativeSharedAugmentation (U₀ := S.openedLevelOpen t V) (V₀ := V)
      (S.openedExteriorFlags t) (fun _ _ hx => hx) k) :=
  quasiIso_relativeSharedAugmentation_comap _ _
    (exists_exteriorSharedLevel S.charts height U ho hd hJ hne)

open Annular Manifold
open scoped ContDiff Manifold

/-- For continuous families of geometric arrow exteriors, the original
marked opening pulls back the intrinsic transverse-level resolution.
The same height tests the cores and the physical aperture centers
(F 354–374, 399–426, 831–854). -/
theorem quasiIso_relativeOpenedGeometricAugmentation (t : CutTangle cut T)
    {H M K N V : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] [CompactSpace M]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {IN : ModelWithCorners ℝ V K} [IsManifold IN ∞ N] {ι : Type} [Finite ι]
    {source : SourceCollars I M ι} {target : TargetCollars IN N ι} {region ends : Set N}
    (exterior : S.diagram.exteriors _⦋1⦌ → C(P, GeometricFramedExterior source target region ends))
    (coordinates : C(P × cut.Face, N)) (height : C^∞⟮IN, N; 𝓘(ℝ), ℝ⟯)
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) :
    let centerHeight : C(P × cut.Face, ℝ) :=
      ⟨height ∘ coordinates, (map_continuous height).comp coordinates.continuous⟩
    let U := fun a l => Opens.comap (exterior a)
      (GeometricFramedExterior.transverseOpen (source := source) (target := target)
        (region := region) (ends := ends) height l)
    let V := restrictLevels (exteriorLevelOpen S.charts centerHeight U) J
    QuasiIso (relativeSharedAugmentation (U₀ := S.openedLevelOpen t V) (V₀ := V)
      (S.openedExteriorFlags t) (fun _ _ hx => hx) k) :=
  S.quasiIso_relativeOpenedAugmentation t _ _
    (fun a p => (GeometricFramedExterior.open_dense_transverseLevels (source := source)
      (target := target) (region := region) (ends := ends) height (exterior a p)).1)
    (fun a p => (GeometricFramedExterior.open_dense_transverseLevels (source := source)
      (target := target) (region := region) (ends := ends) height (exterior a p)).2) hJ hne

end FaceExteriorSubstitution

end ExoticS4
