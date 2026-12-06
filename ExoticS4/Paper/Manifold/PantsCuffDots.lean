import ExoticS4.Paper.Manifold.PantsCuffMovie
import TauCeti.Topology.Sym.Basic
import TauCeti.Topology.Circle.Degree
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Algebra.Homology.ModuleCat.Tensor
import TauCeti.AlgebraicTopology.Singular.Kunneth.Pair
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Moving dots on the marked pants annulus

At T = 0 the disk dot squares to zero. Model its collision faces by the fat
diagonal of the symmetric power of the actual cuff sheet (F 254–266, 447–530,
1217–1244). The relative singular chains concern one fixed supporting
annulus. Comparing them with the exterior-module Hom is a separate step.
-/

noncomputable section

namespace ExoticS4.PantsCuffMovie.Dots

open CategoryTheory Topology
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A repeated point is a collision of two dots on the sheet (F 1217–1244). -/
def collision (X : Type) (j : ℕ) : Set (Sym X j) := {s | ¬ s.val.Nodup}

/-- The relative space of unordered dot positions in weight j (F 254–266). -/
abbrev dotPair (X : Type) [TopologicalSpace X] (j : ℕ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (Sym X j)) (collision X j)

/-- Transport every dot, including coincident ones, along a common map (F 427–438). -/
def transport (j : ℕ) (f : C(X, Y)) : dotPair X j ⟶ dotPair Y j :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Sym.map f, Sym.continuous_map f.continuous⟩)
    (fun _ hs h => hs (Multiset.Nodup.of_map f h))

private def move (j : ℕ) {f g : C(X, Y)} (H : f.Homotopy g) :
    (⟨Sym.map f, Sym.continuous_map f.continuous⟩ : C(Sym X j, Sym Y j)).Homotopy
      ⟨Sym.map g, Sym.continuous_map g.continuous⟩ where
  toFun p := Sym.map (fun x => H (p.1, x)) p.2
  continuous_toFun :=
    (IsOpenQuotientMap.id.prodMap Sym.isOpenQuotientMap_ofFn).continuous_comp_iff.mp
    (show Continuous (fun p : I × (Fin j → X) => Sym.map (fun x => H (p.1, x)) (Sym.ofFn p.2))
      from (Sym.continuous_ofFn.comp (continuous_pi fun i =>
        H.continuous.comp (continuous_fst.prodMk
          ((continuous_apply (A := fun _ : Fin j => X) i).comp continuous_snd)))).congr
          fun p => (Sym.map_ofFn (fun x => H (p.1, x)) p.2).symm)
  map_zero_left s := congrArg (fun h : X → Y => Sym.map h s) (funext H.apply_zero)
  map_one_left s := congrArg (fun h : X → Y => Sym.map h s) (funext H.apply_one)

/-- A motion acts on the relative pair even when distinct points acquire the
same image during the motion (F 447–530). -/
def transportHomotopy (j : ℕ) {f g : C(X, Y)} (H : f.Homotopy g) :
    TopPair.Homotopy (transport j f) (transport j g) :=
  TopPair.ofSubsetHomotopy (B := collision X j) (B' := collision Y j)
    (g₀ := TopCat.ofHom _) (g₁ := TopCat.ofHom _) (move j H)
    fun t _ hs h => hs (Multiset.Nodup.of_map (fun x => H (t, x)) h)

/-- Choose the cup tip as the longitudinal circle of the movie (F 254–266). -/
def tip : Across := ⟨0, by norm_num, by norm_num⟩

/-- Include that circle into the entire embedded filling (F 254–266). -/
def core : C(Circle, ↥annulus.carrier) :=
  parametrization.toContinuousMap.comp ((ContinuousMap.id Circle).prodMk (.const _ tip))

/-- Read the physical angular coordinate of a dot (F 254–266). -/
def angle : C(↥annulus.carrier, Circle) :=
  ContinuousMap.fst.comp parametrization.symm.toContinuousMap

private def scaleAcross (t : I) (u : Across) : Across :=
  ⟨(t : ℝ) * u, (show -1 ≤ (t : ℝ) * u from
    calc -1 ≤ -(t : ℝ) := neg_le_neg t.property.2
         _ = (t : ℝ) * (-1) := (mul_neg_one _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left u.property.1 t.property.1),
    (mul_le_mul_of_nonneg_left u.property.2 t.property.1).trans (by simpa using t.property.2)⟩

/-- Slide back from the core to the original point of the physical annulus.
Running this simultaneously on all dots preserves the fat diagonal (F 447–530). -/
def radial : (core.comp angle).Homotopy (.id _) where
  toFun p := parametrization (angle p.2, scaleAcross p.1 (parametrization.symm p.2).2)
  continuous_toFun := parametrization.continuous.comp ((angle.continuous.comp continuous_snd).prodMk
    (Continuous.subtype_mk (by fun_prop : Continuous fun p : I × ↥annulus.carrier =>
      (p.1 : ℝ) * ((parametrization.symm p.2).2 : ℝ)) _))
  map_zero_left x := congrArg (fun u => parametrization (angle x, u)) (Subtype.ext (zero_mul _))
  map_one_left x := (congrArg (fun u => parametrization (angle x, u))
    (Subtype.ext (one_mul _))).trans (parametrization.apply_symm_apply x)

private theorem transport_comp {Z : Type} [TopologicalSpace Z] (j : ℕ)
    (g : C(Y, Z)) (f : C(X, Y)) :
    transport j f ≫ transport j g = transport j (g.comp f) := by
  ext s : 4 <;> first | exact Subtype.ext (Sym.map_map g f s.val) | exact Sym.map_map g f s

private theorem transport_id (j : ℕ) : transport j (ContinuousMap.id X) = 𝟙 (dotPair X j) := by
  ext s : 4 <;> first | exact Subtype.ext (Sym.map_id s.val) | exact Sym.map_id s

private theorem core_angle (j : ℕ) : transport j core ≫ transport j angle = 𝟙 _ :=
  (transport_comp j angle core).trans ((congrArg (transport j) (ContinuousMap.ext fun a =>
    congrArg Prod.fst (parametrization.symm_apply_apply (a, tip)))).trans (transport_id j))

/-- Deformation of pairs for the specified inclusion and angular projection of dots
(F 447–530). -/
def radialPairs (j : ℕ) : TopPair.Homotopy (transport j angle ≫ transport j core) (𝟙 _) :=
  transport_comp j core angle ▸ transport_id (X := ↥annulus.carrier) j ▸ transportHomotopy j radial

variable (k : Type) [Field k]

/-- Relative chains on independently specified dot positions in the physical sheet.
Singular degree r reads homological degree -r and j dots read q = 2j (F 211–217). -/
abbrev chains (X : Type) [TopologicalSpace X] (j : ℕ) :=
  (dotPair X j).singularChainComplex (ModuleCat.of k k)

/-- Place core configurations on the physical movie (F 254–266, 447–530). -/
def includeChains (j : ℕ) : chains k Circle j ⟶ chains k (↥annulus.carrier) j :=
  (dotPair Circle j).singularChainComplexMap (transport j core) _

/-- Retain the singular prism on each relative chain of collisions (F 498–530). -/
def radialPrism (j : ℕ) :
    Homotopy ((dotPair _ j).singularChainComplexMap (transport j angle) (ModuleCat.of k k) ≫
      includeChains k j) (𝟙 _) := by
  simpa only [includeChains, TopPair.singularChainComplexMap_comp,
    TopPair.singularChainComplexMap_id] using (radialPairs j).singularChainComplexMap
      (ModuleCat.of k k)

/-- Quasi-isomorphism for all configurations on this fixed annulus, relative to
dot collisions, in every weight (F 254–266). -/
theorem includeChains_quasiIso (j : ℕ) : QuasiIso (includeChains k j) :=
  (quasiIso_iff _).mpr fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).mpr
    (TopPair.isIso_singularHomologyMap _ (transport j angle)
      (core_angle j ▸ TopPair.Homotopy.refl _) (radialPairs j) (ModuleCat.of k k) i)

open Convexity TauCeti Simplicial

/-- The two routes from the lower vertex dot to the upper vertex dot.
The negative seam is traversed clockwise (F 254–266, X 4030–4055). -/
def route (negative : Bool) : C(I, Circle) :=
  ⟨fun t => Circle.exp (-Real.pi / 2 + (if negative then -Real.pi else Real.pi) * t),
    Circle.exp.continuous.comp (by fun_prop)⟩

/-- Common start of both bank homotopies (F 254–266). -/
theorem route_start (b : Bool) : route b 0 = Circle.exp (-Real.pi / 2) := by
  simp [route]

/-- Common end of both bank homotopies (F 254–266). -/
theorem route_end (b : Bool) : route b 1 = Circle.exp (Real.pi / 2) := by
  cases b
  · exact congrArg Circle.exp (show -Real.pi / 2 + Real.pi * 1 = Real.pi / 2 by ring)
  · exact (congrArg Circle.exp (show -Real.pi / 2 + -Real.pi * 1 = Real.pi / 2 - 2 * Real.pi
      by ring)).trans (Circle.exp_sub_two_pi _)

/-- The route passes the actual occupied seam at its midpoint (F 254–266). -/
theorem route_mid (b : Bool) :
    route b ⟨1/2, by norm_num, by norm_num⟩ = if b then -1 else 1 :=
  match b with
  | false => (congrArg Circle.exp (show -Real.pi / 2 + Real.pi * (1/2) = 0 by ring)).trans
      Circle.exp_zero
  | true => (congrArg Circle.exp (show -Real.pi / 2 + -Real.pi * (1/2) = -Real.pi
      by ring)).trans (Subtype.ext (by simp [Circle.coe_exp]))

/-- The one-letter seam slide with the physical endpoints fixed (F 254–266). -/
def slide (b : Bool) : Path (Circle.exp (-Real.pi / 2)) (Circle.exp (Real.pi / 2)) where
  toContinuousMap := route b
  source' := route_start b
  target' := route_end b

private theorem slide_angle (b : Bool) :
    Circle.angleChange (slide b) = if b then -Real.pi else Real.pi := by
  rw [Circle.angleChange_eq_sub (slide b)
    (θ := fun t => -Real.pi / 2 + (if b then -Real.pi else Real.pi) * (t : ℝ))
    (by fun_prop) (fun _ => rfl)]
  simp

/-- The negative slide followed by the reverse of the front slide winds clockwise
once. This detects the signed weight-one cycle on the cuff (F 254–266). -/
theorem slide_difference_degree : Circle.degree ((slide true).trans (slide false).symm) = -1 := by
  have h := Circle.angleChange_eq_degree_mul ((slide true).trans (slide false).symm)
  rw [Circle.angleChange_trans, Circle.angleChange_symm, slide_angle, slide_angle] at h
  have h' : (((Circle.degree ((slide true).trans (slide false).symm) : ℤ) : ℝ)) = -1 := by
    apply mul_right_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    calc _ = -Real.pi + -Real.pi := by simpa using h.symm
         _ = _ := by ring
  exact_mod_cast h'

/-- Each dot of a shuffle simplex follows one physical route. Its vertex
labels select the lower (0) or upper (1) end. Constant labels are vertex
dots. Restriction to a face deletes one vertex (F 254–266, 498–505). -/
@[ext] structure Track (d : ℕ) where
  /-- Select the clockwise route through the negative real seam (F 254–266). -/
  negative : Bool
  /-- Lower or upper chamber for the dot at each simplex vertex (F 498–505). -/
  vertices : Fin (d + 1) → Fin 2

/-- Angular position of a labelled dot in its physical simplex (F 254–266). -/
def Track.position {d : ℕ} (a : Track d) :
    C(StdSimplex ℝ (Fin (d + 1)), ↥annulus.carrier) :=
  (core.comp (route a.negative)).comp (StdSimplex.homeomorphI.toContinuousMap.comp
    ⟨StdSimplex.map a.vertices, StdSimplex.continuous_map ℝ _⟩)

/-- A whole simplex of j unordered dot positions on the physical sheet (F 447–530). -/
def positions {j d : ℕ} (a : Fin j → Track d) :
    C(StdSimplex ℝ (Fin (d + 1)), Sym (↥annulus.carrier) j) :=
  ⟨fun z => Sym.ofFn (fun h => (a h).position z),
    Sym.continuous_ofFn.comp (continuous_pi fun h => (a h).position.continuous)⟩

/-- The relative singular chain of this shuffle simplex (F 447–530). -/
def simplex {j d : ℕ} (a : Fin j → Track d) : (chains k (↥annulus.carrier) j).X d :=
  ((dotPair _ j).singularChainComplexπ (ModuleCat.of k k)).f d
    (simplexMapChain (X := TopCat.of _) k (positions a))

/-- Restrict a dot track to the designated face of the simplex (F 498–505). -/
def Track.face {d : ℕ} (a : Track (d + 1)) (i : Fin (d + 2)) : Track d :=
  ⟨a.negative, a.vertices ∘ i.succAbove⟩

private theorem positions_face {j d : ℕ} (a : Fin j → Track (d + 1)) (i : Fin (d + 2))
    (z : StdSimplex ℝ (Fin (d + 1))) :
    positions a (z.map i.succAbove) = positions (fun h => (a h).face i) z :=
  congrArg Sym.ofFn (funext fun h => congrArg
    (fun p => core (route (a h).negative (StdSimplex.homeomorphI p)))
    (z.map_comp i.succAbove (a h).vertices).symm)

private theorem simplex_face {j d : ℕ} (a : Fin j → Track (d + 1)) (i : Fin (d + 2)) :
    let Z := TopCat.of (Sym (↥annulus.carrier) j)
    (TopCat.toSSet.obj Z).δ i ((Z.toSSetObjEquiv _).symm (positions a)) =
      (Z.toSSetObjEquiv _).symm (positions fun h => (a h).face i) :=
  TopCat.δ_toSSetObjEquiv_symm_eq (X := TopCat.of (Sym (↥annulus.carrier) j)) (positions a) i
    (positions fun h => (a h).face i) (positions_face a i)

/-- Signed boundary in every simplex degree of the actual relative singular complex
(F 215–217, 447–530). -/
theorem boundary {j d : ℕ} (a : Fin j → Track (d + 1)) :
    (chains k (↥annulus.carrier) j).d (d + 1) d (simplex k a) =
      ∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) • simplex k (fun h => (a h).face i) := by
  let Z := TopCat.of (Sym (↥annulus.carrier) j)
  let π := (dotPair (↥annulus.carrier) j).singularChainComplexπ (ModuleCat.of k k)
  have h := congrArg (fun f => f.hom (simplexMapChain (X := TopCat.of _) k (positions a)))
    (π.comm (d + 1) d)
  exact h.trans (by
    change (π.f d).hom (((singularChains k).obj Z).d _ _ (simplexMapChain k (positions a))) = _
    rw [simplexMapChain, singularChains_d_simplexChain]
    erw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul (π.f d).hom _ _).trans
      (congrArg (fun s => ((-1 : ℤ) ^ (i : ℕ)) • (π.f d).hom (simplexChain (X := Z) s 1))
        (simplex_face a i)))

/-- An entire colliding face vanishes in the relative complex, before passing
to homology. This is the geometric model of the internal X² face at T = 0
(F 447–530, 1217–1244). -/
theorem simplex_zero_of_collision {j d : ℕ} (a : Fin j → Track d)
    (collide : ∀ z, positions a z ∈ collision _ j) : simplex k a = 0 :=
  let P := dotPair (↥annulus.carrier) j
  let s := (P.fst.toSSetObjEquiv (.op ⦋d⦌)).symm (positions a)
  have inside : Set.range (P.fst.toSSetObjEquiv _ s) ⊆ Set.range P.map :=
    fun _ ⟨z, hz⟩ => hz ▸ ((P.fst.toSSetObjEquiv (.op ⦋d⦌)).apply_symm_apply (positions a)) ▸
      ⟨⟨positions a z, collide z⟩, rfl⟩
  congrArg (fun f => f.hom (1 : k))
    (P.ιChainComplex_comp_singularChainComplexπ_eq_zero (ModuleCat.of k k) s inside)

/-- Internal faces with coincident tracks are zero on chains (F 447–530). -/
theorem simplex_zero_of_equal {j d : ℕ} (a : Fin j → Track d) {p q : Fin j}
    (hne : p ≠ q) (h : (a p).position = (a q).position) : simplex k a = 0 :=
  simplex_zero_of_collision k a fun z hnd =>
    hne ((Sym.nodup_coe_ofFn_iff.mp hnd) (ContinuousMap.congr_fun h z))

/-- A single moving dot crosses its seam at one of the successive steps of
the simplex. The coordinate is the sum of the remaining vertex weights (F 498–505). -/
def letter {d : ℕ} (b : Bool) (p : Fin d) : Track d :=
  ⟨b, fun i => if p.val < i.val then 1 else 0⟩

/-- The intermediate face between two consecutive letters on the same seam
repeats their positions. This holds in arbitrary word length (F 498–505). -/
theorem letter_face_internal {d : ℕ} (p : Fin d) (b : Bool) :
    (letter b p.castSucc).face p.succ.castSucc = (letter b p.succ).face p.succ.castSucc := by
  ext i <;> simp only [letter, Track.face, Function.comp_apply,
    Fin.succAbove, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all [Fin.lt_def] <;> omega

open HomologicalComplex MonoidalCategory
open scoped TensorProduct

/-- Join both named blocks of dots and the fixed vertex dots on the same sheet
(F 254–266, 427–438). -/
def joinDots (m n : ℕ) {c : ℕ} (v : Sym (↥annulus.carrier) c) :
    C(Sym (↥annulus.carrier) m × Sym (↥annulus.carrier) n, Sym (↥annulus.carrier) (m + n + c)) :=
  ⟨fun p => (p.1.append p.2).append v,
    Sym.continuous_append.comp (Sym.continuous_append.prodMk continuous_const)⟩

/-- Relative chains of the physical sheet in one weight (F 447–530). -/
abbrev sheetChains (j : ℕ) := chains k (↥annulus.carrier) j

private def joinPair (m n : ℕ) {c : ℕ} (v : Sym (↥annulus.carrier) c) :
    TopPair.ofSubset (X := TopCat.of (Sym (↥annulus.carrier) m × Sym (↥annulus.carrier) n))
      (Prod.fst ⁻¹' collision _ m ∪ Prod.snd ⁻¹' collision _ n) ⟶
        dotPair (↥annulus.carrier) (m + n + c) :=
  TopPair.ofSubsetMap (TopCat.ofHom (joinDots m n v)) fun _ hp hn =>
    let ab := (Multiset.nodup_add.mp ((Multiset.nodup_add.mp hn).1))
    hp.elim (fun h => h ab.1) (fun h => h ab.2.1)

/-- The signed singular shuffle followed by physical placement, relative to collisions in
either slot. It acts on all chains, including noncycles (F 447–530). -/
def sew (m n : ℕ) {c : ℕ} (v : Sym (↥annulus.carrier) c) :
    sheetChains k m ⊗ sheetChains k n ⟶ sheetChains k (m + n + c) :=
  TopCat.shufflePair (TopCat.of (Sym (↥annulus.carrier) m)) (TopCat.of (Sym (↥annulus.carrier) n))
    (collision _ m) (collision _ n) (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k)) ≫
    TopPair.singularChainComplexMap (joinPair m n v) _ ≫
    ((SSetPair.chainComplexFunctor (ModuleCat k)).map (λ_ (𝟙_ (ModuleCat k))).hom).app
      (TopPair.toSSetPair.obj (dotPair (↥annulus.carrier) (m + n + c)))

/-- The signed image of the two-seam word, with the alpha factor first, and c fixed
vertex dots. The quantum degree is twice the total dot count (F 254–266). -/
def word (m n : ℕ) {c : ℕ} (v : Sym (↥annulus.carrier) c) :
    (sheetChains k (m + n + c)).X (m + n) :=
  (sew k m n v).f _ ((ιTensorObj (sheetChains k m) (sheetChains k n) m n _ rfl).hom
    (simplex k (letter true) ⊗ₜ[k] simplex k (letter false)))

section Evaluation

open Limits

variable {V : Type*} [Category V] [Abelian V] [HasCoproducts.{0} V] {R : V}
  {j : ℕ} {F : ChainComplex V ℕ}

/-- Symmetric power of the cuff annulus relative to its fat diagonal (F 447–530). -/
abbrev sheetPair (j : ℕ) := dotPair (↥annulus.carrier) j

/-- The collision inclusion with the full coefficient object, also for coefficients
in cochain complexes as in the foam family action (F 354–368, 498–530). -/
abbrev collisions (R : V) (j : ℕ) :=
  SSet.chainComplexMap (TopPair.toSSetPair.obj (sheetPair j)).hom R

/-- Exterior substitution on the fixed j-dot family, into a separately supplied target.
The second field specifies the nullhomotopy on *all* collision chains, including
intersections of collision faces (F 354–368, 447–530). -/
structure ExteriorEvaluation (R : V) (j : ℕ) (F : ChainComplex V ℕ) where
  /-- Substitute absolute singular chains in the exterior target (F 354–368). -/
  evaluate : ((𝟭 SSet).obj (TopPair.toSSetPair.obj (sheetPair j)).right).chainComplex R ⟶ F
  /-- Chosen nullhomotopy on all chains supported on collisions (F 498–530). -/
  collisionHomotopy : Homotopy (collisions R j ≫ evaluate) 0

namespace ExteriorEvaluation

variable (E : ExteriorEvaluation R j F)

/-- Extend the specified collision homotopy degreewise along the split injection of
singular simplex summands (F 498–530). -/
def extension (p q : ℕ) :=
  retraction ((collisions R j).f p) ≫ E.collisionHomotopy.hom p q

/-- The extension restricts to the prescribed operator in every degree (F 498–530). -/
theorem extension_restrict (p q : ℕ) :
    (collisions R j).f p ≫ E.extension p q = E.collisionHomotopy.hom p q := by
  exact IsSplitMono.id_assoc _ _

/-- Correct the exterior evaluation by the boundary of the extended homotopy
(F 498–530). -/
def corrected : ((𝟭 SSet).obj (TopPair.toSSetPair.obj (sheetPair j)).right).chainComplex R ⟶ F :=
  E.evaluate - Homotopy.nullHomotopicMap E.extension

private theorem corrected_collision : collisions R j ≫ E.corrected = 0 := by
  simp only [corrected, Preadditive.comp_sub, Homotopy.comp_nullHomotopicMap,
    extension_restrict, ← E.collisionHomotopy.sub_eq_nullHomotopicMap, sub_zero, sub_self]

/-- Placement out of the relative singular complex with the chosen collision homotopy
(F 447–530). -/
def place : (sheetPair j).singularChainComplex R ⟶ F :=
  ((sheetPair j).cokernelSingularChainComplexIso R).inv ≫
    cokernel.desc _ E.corrected E.corrected_collision

/-- A lifted word reads as exterior evaluation minus the differential of the specified
homotopy extension (F 498–530). -/
theorem quotient_place : (sheetPair j).singularChainComplexπ R ≫ E.place = E.corrected := by
  unfold place
  rw [← Category.assoc, TopPair.singularChainComplexπ_comp_cokernelSingularChainComplexIso_inv]
  exact cokernel.π_desc _ _ _

end ExteriorEvaluation

end Evaluation

/-- After a same-seam collision only the two bank endpoints survive in the signed
boundary of a whole length-(r+1) slot (F 498–505). -/
theorem slot_boundary (b : Bool) (r : ℕ) :
    (chains k (↥annulus.carrier) (r + 1)).d (r + 1) r (simplex k (letter b)) =
      simplex k (fun h => (letter b h).face 0) +
      ((-1 : ℤ) ^ (r + 1)) • simplex k (fun h => (letter b h).face (Fin.last (r + 1))) := by
  rw [boundary, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have kill (i : Fin r) : simplex k (fun h => (letter b h).face i.castSucc.succ) = 0 :=
    simplex_zero_of_equal k _ (p := i.castSucc) (q := i.succ) (by simp [Fin.ne_of_lt])
      (congrArg Track.position (letter_face_internal i b))
  simp [kill]

/-- The two external faces of a nonempty slot, with the simplicial signs (F 498–505). -/
abbrev bankFaces (b : Bool) (r : ℕ) : (sheetChains k (r + 1)).X r :=
  simplex k (fun h => (letter b h).face 0) +
    ((-1 : ℤ) ^ (r + 1)) • simplex k (fun h => (letter b h).face (Fin.last (r + 1)))

/-- Both signed bank pairs in a mixed word, with no internal collision faces left.
The sign on the front slot uses the suspended alpha length (F 215–217, 498–505). -/
theorem word_boundary (m n : ℕ) {c : ℕ} (v : Sym (↥annulus.carrier) c) :
    let A := sheetChains k (m + 1)
    let B := sheetChains k (n + 1)
    let d := m + n + 1
    (sheetChains k (m + 1 + (n + 1) + c)).d _ d (word k (m + 1) (n + 1) v) =
      (sew k (m + 1) (n + 1) v).f d
        ((ιTensorObj A B m (n + 1) d (by dsimp [d]; omega)).hom
            (bankFaces k true m ⊗ₜ[k] simplex k (letter false)) +
          ((-1 : ℤˣ) ^ (m + 1)) • (ιTensorObj A B (m + 1) n d (by dsimp [d]; omega)).hom
            (simplex k (letter true) ⊗ₜ[k] bankFaces k false n)) := by
  let A := sheetChains k (m + 1)
  let B := sheetChains k (n + 1)
  let s := sew k (m + 1) (n + 1) v
  have h := d_ιTensorObj_tmul A B rfl (ComplexShape.down_mk (m + 1) m rfl)
    (ComplexShape.down_mk (n + 1) n rfl) (j' := m + n + 1) (by omega) (by omega)
    (simplex k (letter true)) (simplex k (letter false))
  exact (congrArg (fun f => f.hom ((ιTensorObj A B (m + 1) (n + 1) _ rfl).hom
    (simplex k (letter true) ⊗ₜ[k] simplex k (letter false))))
    (s.comm (m + 1 + (n + 1)) (m + n + 1))).trans
    (congrArg (s.f _).hom (by simpa only [A, B, slot_boundary, bankFaces] using! h))

/-- Send the signed word into the supplied exterior target using the actual collision
homotopy there (F 354–368, 498–530). -/
def placeWord (m n : ℕ) {c : ℕ} {F : ChainComplex (ModuleCat k) ℕ}
    (E : ExteriorEvaluation (ModuleCat.of k k) (m + n + c) F)
    (v : Sym (↥annulus.carrier) c) : F.X (m + n) :=
  E.place.f _ (word k m n v)

/-- Start/end deletions pin the extremal letter at the upper/lower vertex.
The labels are independent of which occupied seam was crossed (F 498–505). -/
theorem letter_end_faces (b : Bool) (r : ℕ) :
    ((letter b (0 : Fin (r + 1))).face 0).vertices = (fun _ => 1) ∧
    ((letter b (Fin.last r)).face (Fin.last (r + 1))).vertices = (fun _ => 0) := by
  constructor <;> funext i <;> simp [letter, Track.face]
  omega

/-- The prescribed homotopy is retained when passing from absolute evaluation
to evaluation through the strict collision quotient (F 498–530). -/
def ExteriorEvaluation.placementHomotopy {V : Type*} [Category V] [Abelian V]
    [Limits.HasCoproducts.{0} V] {R : V} {j : ℕ} {F : ChainComplex V ℕ}
    (E : ExteriorEvaluation R j F) :
    Homotopy E.evaluate ((sheetPair j).singularChainComplexπ R ≫ E.place) :=
  have e : E.evaluate - E.corrected = Homotopy.nullHomotopicMap E.extension := by
    unfold ExteriorEvaluation.corrected
    abel
  have H : Homotopy E.evaluate E.corrected := Homotopy.equivSubZero.symm
    (e ▸ Homotopy.nullHomotopy E.extension
      (fun p q h => (congrArg (retraction ((collisions R j).f p) ≫ ·)
        (E.collisionHomotopy.zero p q h)).trans (Limits.comp_zero)))
  H.trans (Homotopy.ofEq E.quotient_place.symm)

end ExoticS4.PantsCuffMovie.Dots
