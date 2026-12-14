/- Link homology and maps of presented movies, F l.1272–1302. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse
public import ExoticS4.Lib.Gl2.Tangle.QuantumFibre
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Basic
public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Movie.FramedVocabulary

/-!
# Presented link movies in the reduced foam disk

The link complex is the reduced Hom from the empty foam to the closed diagram
complex. A movie acts by the class of its signed chain map, using the reduced
Hom composition. This preserves composition and detects actual chain homotopies.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace FoamCat.Reduced

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {C : Type}

/-- A quantum-degree-zero foam matrix in the full Hom after setting `T = 0`
(F l.1196–1200, 1272–1283). -/
def reducedMatrix (K L : Cx (FoamCat P k C)) : (K.X ⟶ L.X) →ₗ[k] (homComplex K L).V :=
  (reduceHom K L).f.comp (FoamCat.matrixIncl K L)

theorem reducedMatrix_d (K L : Cx (FoamCat P k C)) (f : K.X ⟶ L.X) :
    (homComplex K L).d (reducedMatrix K L f) =
      reducedMatrix K L (Cx.homDifferential (k := k) K L f) := by
  change _ = (reduceHom K L).f (FoamCat.matrixIncl K L _)
  rw [reducedMatrix, LinearMap.comp_apply, ← (reduceHom K L).comm_apply, FoamCat.matrixIncl_d]

/-- A chain map gives a cocycle in the reduced Hom complex (F l.1272–1283). -/
theorem reducedMatrix_closed {K L : Cx (FoamCat P k C)} (f : K ⟶ L) :
    (homComplex K L).d (reducedMatrix K L f.f) = 0 := by
  rw [reducedMatrix_d, show Cx.homDifferential (k := k) K L f.f = 0 from f.closed, map_zero]

/-- The class of the actual reduced movie matrix (F l.1272–1302). -/
def chainClass {K L : Cx (FoamCat P k C)} (f : K ⟶ L) : (homComplex K L).H :=
  (homComplex K L).cls (reducedMatrix K L f.f) (reducedMatrix_closed f)

/-- A signed chain homotopy gives a coboundary in the reduced Hom. -/
theorem chainClass_eq_of_homotopic {K L : Cx (FoamCat P k C)} {f g : K ⟶ L}
    (h : Cx.Homotopic f g) : chainClass f = chainClass g := by
  obtain ⟨H⟩ := h
  apply (homComplex K L).cls_eq_of_sub_eq_d _ _ (reducedMatrix K L H.h)
  rw [reducedMatrix_d, ← map_sub]
  congr 1
  rw [Cx.homDifferential_apply, Cx.matrixSign_of_homog H.deg, H.eq]
  norm_num [Preadditive.neg_comp]
  abel

theorem reducedMatrix_comp {K L N : Cx (FoamCat P k C)} (f : K.X ⟶ L.X) (g : L.X ⟶ N.X) :
    homCompL K L N (reducedMatrix L N g) (reducedMatrix K L f) =
      reducedMatrix K N (f ≫ g) := by
  exact (homCompL_reduce K L N _ _).symm.trans
    (congrArg (reduceHom K N).f (FoamCat.matrixIncl_comp K L N f g))

/-- Postcompose the Hom out of the specified vacuum by a chain map
(F l.1287–1298). -/
def mapFrom (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)} (f : K ⟶ L) :
    (homComplex vacuum K).H →ₗ[k] (homComplex vacuum L).H :=
  (homComp vacuum K L).mapH₂ (chainClass f)

/-- Homotopic movie maps act equally on the Hom out of the vacuum. -/
theorem mapFrom_homotopic (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)}
    {f g : K ⟶ L} (h : Cx.Homotopic f g) : mapFrom vacuum f = mapFrom vacuum g :=
  congrArg ((homComp vacuum K L).mapH₂) (chainClass_eq_of_homotopic h)

/-- The empty movie acts by the identity. -/
theorem mapFrom_id (vacuum K : Cx (FoamCat P k C)) :
    mapFrom vacuum (𝟙 K) = LinearMap.id := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := (homComplex vacuum K).exists_cls ξ
  rw [mapFrom, chainClass, GComplex.Hom.mapH₂_cls]
  apply GComplex.cls_congr
  exact (TensorProduct.lift.tmul _ _).trans (homId_comp vacuum K x)

/-- Postcomposition by a concatenated movie is composition of the induced maps. -/
theorem mapFrom_comp (vacuum : Cx (FoamCat P k C)) {K L N : Cx (FoamCat P k C)}
    (f : K ⟶ L) (g : L ⟶ N) :
    mapFrom vacuum (f ≫ g) = (mapFrom vacuum g).comp (mapFrom vacuum f) := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := (homComplex vacuum K).exists_cls ξ
  simp only [mapFrom, chainClass, LinearMap.comp_apply, GComplex.Hom.mapH₂_cls]
  apply GComplex.cls_congr
  change TensorProduct.lift (homCompL vacuum K N) (reducedMatrix K N (f.f ≫ g.f) ⊗ₜ[k] x) =
    TensorProduct.lift (homCompL vacuum L N) (reducedMatrix L N g.f ⊗ₜ[k]
      TensorProduct.lift (homCompL vacuum K L) (reducedMatrix K L f.f ⊗ₜ[k] x))
  simp only [TensorProduct.lift.tmul]
  rw [← reducedMatrix_comp, homCompL_assoc]

/-- Inverse geometric recuts or pole changes give inverse maps on the reduced
vacuum Hom when their signed movies are homotopy inverses (F l.1294–1302). -/
def mapFromEquiv (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)}
    (e : Cx.HEquiv K L) : (homComplex vacuum K).H ≃ₗ[k] (homComplex vacuum L).H :=
  LinearEquiv.ofLinearMap (mapFrom vacuum e.hom) (mapFrom vacuum e.inv)
    ((mapFrom_comp vacuum e.inv e.hom).symm.trans
      ((mapFrom_homotopic vacuum e.inv_hom).trans (mapFrom_id vacuum L)))
    ((mapFrom_comp vacuum e.hom e.inv).symm.trans
      ((mapFrom_homotopic vacuum e.hom_inv).trans (mapFrom_id vacuum K)))

/-- A degree-zero chain map has bidegree `(0, 0)` in the reduced Hom cohomology. -/
theorem chainClass_mem_Hdeg {K L : Cx (FoamCat P k C)} (f : K ⟶ L) :
    chainClass f ∈ (homComplex K L).Hdeg 0 0 :=
  (homComplex K L).cls_mem_Hdeg _
    ((reduceHom K L).map_mem_deg (FoamCat.matrixIncl_homog K L 0 f.f f.deg))

/-- Postcomposition by a degree-zero chain map preserves every bidegree `(h, q)`. -/
theorem mapFrom_mem_Hdeg (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)}
    (f : K ⟶ L) {h q : ℤ} {x : (homComplex vacuum K).H}
    (hx : x ∈ (homComplex vacuum K).Hdeg h q) :
    mapFrom vacuum f x ∈ (homComplex vacuum L).Hdeg h q := by
  simpa only [mapFrom, zero_add] using
    (homComp vacuum K L).mapH₂_mem_Hdeg (chainClass_mem_Hdeg f) hx

/-- The two directions of a chain homotopy equivalence identify each homogeneous
summand of the reduced vacuum Hom (F l.1287–1298). -/
theorem mapFromEquiv_map_Hdeg (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)}
    (e : Cx.HEquiv K L) (h q : ℤ) :
    ((homComplex vacuum K).Hdeg h q).map (mapFromEquiv vacuum e).toLinearMap =
      (homComplex vacuum L).Hdeg h q :=
  le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun _ hx => mapFrom_mem_Hdeg vacuum e.hom hx)
    (fun _ hx => (Submodule.mem_map_equiv _).2 (mapFrom_mem_Hdeg vacuum e.inv hx))

/-- Include a degree-shifted chain map in the reduced Hom at its actual
quantum degree (F l.1272–1283). -/
def shiftedChainClass {K L : Cx (FoamCat P k C)} (q : ℤ)
    (f : K ⟶ (FoamCat.shiftCx q).obj L) : (homComplex K L).H :=
  let a := FoamCat.homIncl K L q f.f
  (homComplex K L).cls ((reduceHom K L).f a)
    ((reduceHom K L).map_closed (FoamCat.homIncl_closed q f))

theorem shiftedChainClass_mem {K L : Cx (FoamCat P k C)} (q : ℤ)
    (f : K ⟶ (FoamCat.shiftCx q).obj L) : shiftedChainClass q f ∈ (homComplex K L).Hdeg 0 q :=
  (homComplex K L).cls_mem_Hdeg _
    ((reduceHom K L).map_mem_deg (FoamCat.homIncl_deg q f))

/-- The normalized matrix homotopy gives the primitive in the full reduced
foam Hom, at the same quantum shift (F 578–586, 1272–1302). -/
theorem shiftedHomotopy_d {K L : Cx (FoamCat P k C)} {q : ℤ}
    {f g : K ⟶ (FoamCat.shiftCx q).obj L} (H : Cx.Homotopy f g) :
    let put := (reduceHom K L).f ∘ₗ FoamCat.homIncl K L q
    (homComplex K L).d (put H.h) = put f.f - put g.f := by
  let incl := FoamCat.homIncl K L q
  let reduce := (reduceHom K L).f
  change _ = reduce (incl f.f) - reduce (incl g.f)
  rw [← map_sub, ← map_sub]
  have hd : (FoamCat.homComplexQ K L q).d H.h = f.f - g.f := by
    change Cx.homDifferential (k := k) K ((FoamCat.shiftCx q).obj L) H.h = _
    rw [Cx.homDifferential_apply, Cx.matrixSign_of_homog H.deg, H.eq]
    norm_num [Preadditive.neg_comp]
    abel
  exact ((reduceHom K L).comm_apply _).symm.trans
    (congrArg reduce ((FoamCat.hom_d_incl K L q _).trans (congrArg incl hd)))

/-- Homotopies between maps with the same target shift preserve the cohomology class. -/
theorem shiftedChainClass_eq_of_homotopic {K L : Cx (FoamCat P k C)} {q : ℤ}
    {f g : K ⟶ (FoamCat.shiftCx q).obj L} (h : Cx.Homotopic f g) :
    shiftedChainClass q f = shiftedChainClass q g :=
  let ⟨H⟩ := h
  (homComplex K L).cls_eq_of_sub_eq_d _ _ _ (shiftedHomotopy_d H)

/-- A movie of quantum degree `q` gives a map between unshifted link spaces,
using composition with its class of bidegree `(0,q)` (F l.1272–1283). -/
def mapFromShift (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)} (q : ℤ)
    (f : K ⟶ (FoamCat.shiftCx q).obj L) :
    (homComplex vacuum K).H →ₗ[k] (homComplex vacuum L).H :=
  (homComp vacuum K L).mapH₂ (shiftedChainClass q f)

theorem mapFromShift_homotopic (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)}
    {q : ℤ} {f g : K ⟶ (FoamCat.shiftCx q).obj L} (h : Cx.Homotopic f g) :
    mapFromShift vacuum q f = mapFromShift vacuum q g :=
  congrArg ((homComp vacuum K L).mapH₂) (shiftedChainClass_eq_of_homotopic h)

/-- The actual quantum shift adds to the label's quantum degree, and leaves
its homological degree unchanged. -/
theorem mapFromShift_mem (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)} {q : ℤ}
    (f : K ⟶ (FoamCat.shiftCx q).obj L) {x : (homComplex vacuum K).H} {h r : ℤ}
    (hx : x ∈ (homComplex vacuum K).Hdeg h r) :
    mapFromShift vacuum q f x ∈ (homComplex vacuum L).Hdeg h (q + r) := by
  simpa only [mapFromShift, zero_add] using
    (homComp vacuum K L).mapH₂_mem_Hdeg (shiftedChainClass_mem q f) hx

end FoamCat.Reduced

namespace Diagram

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- The vacuum of the empty disk (F l.1287–1298). -/
def vacuum : Cx (FoamCat P k Empty) := Cx.single (MovieTool.BentMorse.empty 0) 0

/-- The complex computing a presented link's homology in the undeformed foam disk
(F l.1272–1302). -/
abbrev linkComplex (D : Diagram P k Empty) : GComplex k :=
  FoamCat.Reduced.homComplex vacuum D.complex

end Diagram

namespace SweepAround.TransferPair

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}

/-- K.7 applied to the actual signed movie evaluator gives positive identity on
link homology (MWW Theorem 1.1, F l.1294–1302). -/
theorem mapLinkHomology_loop (S : TransferPair Event)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (k7 : S.IdentityLaw eventMap) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (S.loop.map eventMap) = LinearMap.id :=
  (FoamCat.Reduced.mapFrom_homotopic _ k7).trans (FoamCat.Reduced.mapFrom_id _ _)

end SweepAround.TransferPair

end ExoticS4.Gl2.Tangle

namespace ExoticS4.Movie.FramedMovie

open CategoryTheory Gl2.Tangle

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} {Label : Type} {T : LocalTemplates P k Label}

/-- The homology map of a closed framed presentation, using its supplied signed evaluator
(F l.1272–1302). The quantum grading of the underlying complexes uses the stored shifts. -/
def mapLinkHomology (eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)) {B : DiagramBoundary Empty}
    {D E : FramedDiagram P k B} (film : FramedMovie T D E) :
    D.diagram.linkComplex.H →ₗ[k] E.diagram.linkComplex.H :=
  FoamCat.Reduced.mapFrom Diagram.vacuum (film.rawMap eventMap)

/-- A constant framed movie gives the identity of the presented link homology. -/
theorem mapLinkHomology_identity (eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)) {B : DiagramBoundary Empty}
    (D : FramedDiagram P k B) :
    (FramedMovie.identity (T := T) D).mapLinkHomology eventMap = LinearMap.id :=
  FoamCat.Reduced.mapFrom_id _ _

/-- Concatenation of framed movies composes the induced maps. -/
theorem mapLinkHomology_then (eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)) {B : DiagramBoundary Empty}
    {D E F : FramedDiagram P k B} (m : FramedMovie T D E) (n : FramedMovie T E F) :
    (m.then n).mapLinkHomology eventMap =
      (n.mapLinkHomology eventMap).comp (m.mapLinkHomology eventMap) :=
  FoamCat.Reduced.mapFrom_comp _ _ _

/-- A local movie-move or sweep-around chain comparison descends with its sign intact. -/
theorem mapLinkHomology_eq (eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)) {B : DiagramBoundary Empty}
    {D E : FramedDiagram P k B} {film film' : FramedMovie T D E}
    (h : Cx.Homotopic (film.rawMap eventMap) (film'.rawMap eventMap)) :
    film.mapLinkHomology eventMap = film'.mapLinkHomology eventMap :=
  FoamCat.Reduced.mapFrom_homotopic _ h

end ExoticS4.Movie.FramedMovie
