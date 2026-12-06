module

public import ExoticS4.Lib.Movie.MM7ProductCylinder

/-!
# Product cylinders of the stationary MM7 cut systems

F 582–601, 1272–1283. These four models use the boundary, lifted arcs and
ordered normal germs of MM7Endpoints. The evaluator reads the depth carried
by the supplied ambient path. The finite recut is used for the generated-Hom
membership proof after checking each component of the independent matrix.
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie.MM7Endpoints.ProductCylinder
open CategoryTheory Gl2.Tangle MovieTool MM7Recut FoamCat Web
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The only supported models are the four actual stationary cut words. -/
inductive Endpoint : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type where
  | still (r : Recut) (ref : ℤ) : Endpoint boundary .planarIsotopy
      (r.source.decorated ref) (r.target.decorated ref)

/-- An ambient product path. Endpoints refer to the two cut presentations
of one smooth arc. Stationarity on the whole ambient space protects both
end collars, the exterior and the entire ordered normal germ. -/
structure Cell {C : Type} (B : DiagramBoundary C) (kind : AdditionalKind Empty)
    (D E : FramedDiagram P k B) where
  /-- The checked pair of decorated presentations of a single scene. -/
  endpoints : Endpoint B kind D E
  /-- The actual smooth ambient path used to carry the marked strips. -/
  motion : TauCeti.Diffeotopy 𝓘(ℝ, ProjectionBranch.HeightGraph.Ambient) ∞
    ProjectionBranch.HeightGraph.Ambient
  /-- The product fixes every point, including the exterior normal germs. -/
  fixed : ∀ t z, motion (t, z) = z

/-- Local vocabulary restricted to these planar product cells. -/
def templates : LocalTemplates P k Empty where
  additional := Cell
  morse _ _ _ _ := Empty
  exterior _ := Empty

/-- Carry the actual stationary germ and its independent framing ledger. -/
def template (r : Recut) (ref : ℤ) :
    AdditionalTemplate (templates (P := P) (k := k)) boundary .planarIsotopy
      (r.source.decorated ref) (r.target.decorated ref) where
  framing := r.framing ref
  model := ⟨.still r ref, Recut.path, fun t z => (Recut.path_geometry r t 0 z).1⟩

/-- Project the transported mark back onto the depth coordinate. -/
def carry {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (g : AdditionalTemplate templates B .planarIsotopy D E) (scene : Scene) (u : ℝ) : ℝ :=
  (g.model.motion (1, scene.arc u)).2

theorem carry_eq {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (g : AdditionalTemplate templates B .planarIsotopy D E) (scene : Scene) :
    carry g scene = id := by
  funext u
  unfold carry
  rw [g.model.fixed]
  rfl

/-- Evaluate the measured return strips on the supplied planar path. -/
def evalFirst {ref : ℤ} (g : AdditionalTemplate (templates (P := P) (k := k))
    boundary .planarIsotopy (Presentation.firstCurl.decorated ref)
      (Presentation.secondSource.decorated ref)) : firstSource (P := P) (k := k) ⟶ firstTarget :=
  ofEntries (firstBlockAlong (carry g .curl)) e1.iso.hom (by
    rw [carry_eq]; exact firstBlock_eq)

/-- Evaluate the four bigon strips on the supplied planar path. -/
def evalBigon {ref : ℤ} (g : AdditionalTemplate (templates (P := P) (k := k))
    boundary .planarIsotopy (Presentation.secondTarget.decorated ref)
      (Presentation.bigon.decorated ref)) : bigonSource (P := P) (k := k) ⟶ bigonTarget :=
  ofEntries (bigonBlockAlong (carry g .bigon)) e2.iso.hom (by
    rw [carry_eq]; exact bigonBlock_eq)

private theorem zero_functor {C : Type} :
    shiftFunctor P k C 0 = 𝟭 _ := by
  apply Functor.hext
  · rintro ⟨e, w, n⟩
    cases n <;> rfl
  · rintro ⟨e, w, n⟩ ⟨e', w', m⟩ a
    cases n <;> cases m <;> rfl

private theorem map_id_obj {C : Type} (F : FoamCat P k C ⥤ FoamCat P k C)
    [F.Additive] (h : F = 𝟭 _) (K : Cx (FoamCat P k C)) : (Cx.map F).obj K = K := by
  subst F
  rfl

/-- A written zero quantum offset preserves the complex exactly. -/
theorem zero_offset {C : Type} (K : Cx (FoamCat P k C)) :
    K = (shiftCx 0).obj K :=
  (map_id_obj _ zero_functor K).symm

/-- Signed e1 at its distinct raw offsets. -/
def firstRealization (ref : ℤ) : RecutRealization (templates (P := P) (k := k))
    (Presentation.firstCurl.decorated ref) (Presentation.secondSource.decorated ref)
    0 1 e1 evalFirst where
  source := zero_offset _
  target := rfl
  geometry := template .e1 ref
  cylinder := Cx.Homotopic.of_eq (ofEntries_eq _ _ _)

/-- Signed e2 at the unshifted bigon endpoints. -/
def bigonRealization (ref : ℤ) : RecutRealization (templates (P := P) (k := k))
    (Presentation.secondTarget.decorated ref) (Presentation.bigon.decorated ref)
    0 0 e2 evalBigon where
  source := zero_offset _
  target := zero_offset _
  geometry := template .e2 ref
  cylinder := Cx.Homotopic.of_eq (ofEntries_eq _ _ _)

/-- The two marked halves of the crossingless component. -/
def half (u : ℝ) : Bool := decide (0 ≤ u)

private theorem half_surjective : Function.Surjective half := by
  rintro (_ | _)
  · exact ⟨-1, by norm_num [half]⟩
  · exact ⟨1, by norm_num [half]⟩

/-- A connected product sheet has one pigment at every input and output mark. -/
def strandEntry (carry : ℝ → ℝ) (σ τ : Bool → Bool) : R :=
  chi (∀ u v : ℝ, σ (half u) = τ (half (carry v)))

private theorem strandEntry_eq : (strandEntry id : Matrix _ _ R) =
    (curlStrand (P := P) (k := k)).web.proj := by
  funext σ τ
  have eqv : (∀ u v : ℝ, σ (half u) = τ (half (id v))) ↔
      (curlStrand (P := P) (k := k)).web.Adm σ ∧ σ = τ := by
    rw [curlStrand_adm]
    constructor
    · intro h
      have allEq (a b : Bool) : σ a = τ b := by
        obtain ⟨u, rfl⟩ := half_surjective a
        obtain ⟨v, rfl⟩ := half_surjective b
        exact h u v
      exact ⟨(allEq false false).trans (allEq true false).symm, funext fun a => allEq a a⟩
    · rintro ⟨h, rfl⟩ u v
      cases half u <;> cases half (id v) <;> simp_all
  unfold strandEntry
  rw [chi_congr eqv]
  by_cases h : σ = τ
  · subst τ; simp only [eq_self, and_true, proj_apply_self]
  · rw [proj_apply_ne _ h]; simp [h, chi]

/-- Final e3 as a cube program, using the checked equality of cut presentations. -/
def across {C : Type} {K L : Cx (FoamCat P k C)} (h : K = L) : CubeRecut K L :=
  h ▸ CubeRecut.identity K

theorem across_hom {C : Type} {K L : Cx (FoamCat P k C)} (h : K = L) :
    (across h).iso.hom = eqToHom h := by
  subst L
  exact CubeRecut.iso_identity K

private theorem eqToHom_f {C : Type} {K L : Cx (FoamCat P k C)} (h : K = L) :
    (eqToHom h).f = eqToHom (congrArg Cx.X h) := by cases h; rfl

private theorem final_component :
    (e3 (P := P) (k := k)).hom.f () () =
      𝟙 ((curlStrand (P := P) (k := k)).shiftBy 1) := by
  have hf : (e3 (P := P) (k := k)).hom.f =
      𝟙 (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex.X :=
    eqToHom_f final_complex
  rw [hf]
  exact Mat_.id_apply_self (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex.X ()

/-- Direct connected-sheet evaluator of the initial stationary cut. -/
def evalStart {ref : ℤ} (g : AdditionalTemplate (templates (P := P) (k := k)) boundary
    .planarIsotopy (Presentation.initial.decorated ref) (Presentation.initial.decorated ref)) :
    ReidemeisterDiagram.positiveStrand.complex ⟶
      (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex :=
  ofEntries (fun _ _ => strandEntry (carry g .strand)) (𝟙 _) (by
    rintro ⟨⟩ ⟨⟩
    rw [carry_eq]
    change _ = ((𝟙 (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex.X) () ()).val
    rw [Mat_.id_apply_self]
    exact strandEntry_eq)

/-- Direct connected-sheet evaluator of the final stationary cut. -/
def evalEnd {ref : ℤ} (g : AdditionalTemplate (templates (P := P) (k := k)) boundary
    .planarIsotopy (Presentation.finalMatching.decorated ref)
      (Presentation.initial.decorated ref)) :
    (shiftCx 1).obj (Presentation.finalMatching.diagram (P := P) (k := k)).complex ⟶
      ReidemeisterDiagram.positiveStrand.complex :=
  ofEntries (fun _ _ => strandEntry (carry g .strand)) e3.hom (by
    rintro ⟨⟩ ⟨⟩; rw [carry_eq, final_component]; exact strandEntry_eq)

/-- Signed stationary e0 at offsets (0,0). -/
def startRealization (ref : ℤ) : RecutRealization (templates (P := P) (k := k))
    (Presentation.initial.decorated ref) (Presentation.initial.decorated ref)
    0 0 (CubeRecut.identity ReidemeisterDiagram.positiveStrand.complex) evalStart where
  source := zero_offset _
  target := zero_offset _
  geometry := template .e0 ref
  cylinder := Cx.Homotopic.of_eq ((ofEntries_eq _ _ _).trans (CubeRecut.iso_identity _).symm)

/-- Signed stationary e3 at offsets (1,0). -/
def endRealization (ref : ℤ) : RecutRealization (templates (P := P) (k := k))
    (Presentation.finalMatching.decorated ref) (Presentation.initial.decorated ref)
    1 0 (across final_complex) evalEnd where
  source := rfl
  target := zero_offset _
  geometry := template .e3 ref
  cylinder := Cx.Homotopic.of_eq ((ofEntries_eq _ _ _).trans (across_hom _).symm)

/-- Applying the common quantum shift to the geometrically evaluated
cylinder changes none of its entries, including off-diagonal zeroes. -/
theorem offset_hom {C : Type} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L) (n : ℤ) :
    (shiftCx n).map r.iso.hom = (r.offset n).iso.hom := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  change (shiftFunctor P k C n).map (r.iso.hom.f i j) = (r.offset n).iso.hom.f i j
  by_cases h : r.vertex i = j
  · subst j
    rw [show r.iso.hom.f i (r.vertex i) = _ from r.matrix_vertex i]
    exact ((r.offset n).matrix_vertex i).symm
  · have h₀ : r.iso.hom.f i j = 0 := dite_eq_right h
    have h₁ : (r.offset n).iso.hom.f i j = 0 := dite_eq_right h
    rw [h₀, h₁, Functor.map_zero]

end ExoticS4.Movie.MM7Endpoints.ProductCylinder
