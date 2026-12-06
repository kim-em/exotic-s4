/-
Paper X, Part III, Sections 8-10: handles, the cable space and the polygon module.
-/
module

public import ExoticS4.Paper.Sewing
public import ExoticS4.Paper.AnnularClosure
public import ExoticS4.Lib.Algebra.Toolkit
public import ExoticS4.Paper.Handles.BoundaryDefect
public import ExoticS4.Paper.Handles.Pages
public import ExoticS4.Paper.Handles.Sewing
public import ExoticS4.Paper.Handles.MatchedCableScalars
public import ExoticS4.Lib.Homological.DGCat.SheetProjector

/-!
# Handles and the polygon module (paper X, Sections 8-10)

`PolygonModule S` is the structure parameter for the final (first-jet) localization
`W^fin = N_f ⊗^L_{R_f} K_f` of the vacuum sewing `S`, the ring `A_f` of matched scalars and its
injection into `H_δ^0 N_f` (Theorem 10.6). Blueprint nodes III.12-III.22.

**Interface warnings.**
* The matched scalar ring, its trace coefficients and its right cable action
  use the signed arc presentation. Identifying it with the localized geometric
  handle and polygon coefficients remains an input. The handle and slot
  interfaces retain the abstract rings `SH` and `slotJet`.
* Corollary 8.4 retains the relative layer bounds `n - p`. Theorem 8.5 has additional
  intermediate collar comparisons and a punctured-torus bound over the joint jet ring;
  `thm_8_5_1` records the slot strictness consequence used downstream.
  The central bars and first-jet square for Theorem 8.5(3) are in `Handles/Pages.lean`.
  See `blueprint/sec8-9.md` for the geometric construction of these models.
* "The cleaved description gives `N = P ⊗_{E_m} (Q_H ⊗_B R_c)`" (X l.6401) is asserted where
  it is used. It enters through the bar skeleta `skel` of `N_f` and their layers `word`.
* The scalar injection of Theorem 10.6 and the strictness of Corollary 8.4 are theorems
  (`PolygonData.thm_10_6_injective`, `PolygonData.cor_8_4`), assembled from the steps of the
  paper's proofs: the double filtration of Proposition 8.3, the bounds on its terms, the bar
  skeleta, Proposition 9.3 for the cable unit. Those steps are fields. An interface cannot do
  more: the terms `layer p n` and the words `word c s` are data, not formulas in the annular
  defect and the jet rings.
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k]

/-- The eleven torus slots in Figure 2 and Table 1, ordered by their seam pairs
(X l.554–562, 580–589). -/
def polygonSlotSeams : Fin 11 → Fin 8 × Fin 8 :=
  ![(0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (1, 7),
    (2, 3), (2, 4), (2, 5), (4, 6), (5, 7)]

/-- The slots on the four pants, in the cuff order of Table 1 (X l.580–589). -/
def pantsSlot (i : Fin 4) : Fin 3 → Fin 11 :=
  ![![0, 2, 1], ![3, 4, 5], ![6, 7, 8], ![0, 3, 6]] i

/-- The exterior slot retained across the changes at A and the neighboring
pants (X l.7967–7974, 7997–8014). -/
def slotOneFour : Fin 11 := 4

/-- **The data of the polygon module and the final localization** (nodes III.12-III.22),
before the sign sectors. `PolygonModule` extends this structure. -/
structure PolygonData {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} (S : VacuumSewing G K pin) where
  /-- The annular theory (Theorem 7.1), whose defect `D` gives the coefficient object of
  Proposition 8.1 and Lemma 8.2 (node III.12; X l.4971-5073): "`H^*(D_+)` vanishes below
  degree 2, `M = H²(D_+)` has no invariants". -/
  annular : AnnularTheory k
  /-- The annular theory is that of the gluing theory `G`: Claim 4.0 (node II.1;
  X l.1752-1760). -/
  annularTie : AnnularComparison G.gl2 annular
  /-- The arc ring `S_H` of the free-pair character variety of the handles (Corollary 8.4). -/
  SH : Type
  [shRing : CommRing SH]
  [shAlg : Algebra k SH]
  /-- The handle algebra at the exterior vacuum. -/
  handleAlg : DGCat k
  /-- The inclusion `S_H → R_H`. -/
  classicalToHandle : DGCat.DGFunctor (DGCat.ofAlgebra SH) handleAlg
  /-- The terms of indices `(p, n)` of the double filtration of **Proposition 8.3** (node
  III.13; X l.5155-5174) of the handle coefficient, as modules over `S_H`: `p` counts the
  occurrences of `D_+` and `n` their total cohomological degree. -/
  layer : ℕ → ℕ → (DGCat.ofAlgebra (k := k) SH).LeftModule
  /-- **Corollary 8.4** (node III.14; X l.5388-5393, from the graph estimate (8.2),
  X l.5250-5387): "On the term of indices `(p, n)` ... Derived tensor with any ordinary
  `S_H`-module leaves this term in degrees `δ ≥ n - p`." -/
  cor_8_4_layer : ∀ p n : ℕ, (layer p n).HasRelativeBound ((n : ℤ) - p)
  /-- **Proposition 8.3** for the handle comparison (X l.5167-5174, 5388-5390): the cofibre of
  `S_H → R_H`, tested against a module `T`, "admit[s] an exhaustive increasing filtration
  indexed by `p ≥ 0`. Its associated graded has an exhaustive increasing filtration indexed by
  `n ≥ 0`", with the terms `layer p n` as double associated graded. "Its classical term is
  the arc ring `S_H`", so the cofibre has only the terms with `p ≥ 1`; a mark has degree
  `j ≥ 2` (X l.5162-5166: `Q = 1 ⊕ ⨁_{j ≥ 2} H_δ^j(D_+)[-j]`, indices `(1, j)`), so
  `n ≥ 2p`. -/
  handle_filtration : ∀ T : (DGCat.ofAlgebra (k := k) SH).RightModule, T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor T (classicalToHandle.leftCofiber ()))
      (fun p n => DGCat.barTensor T (layer (p + 1) (2 * (p + 1) + n)))
  /-- The bound on the cofibre of `S_H → R_H` as a right module ("The filtrations respect
  collar actions, radial duality", X l.5172-5173; the two sides are exchanged by radial
  duality). -/
  cor_8_4_right : (classicalToHandle.rightCofiber ()).HasRelativeBound 1
  /-- The jet ring `J_e` of the squared trace at slot `e`. -/
  slotJet : Fin 11 → Type
  [slotJetRing : ∀ e, CommRing (slotJet e)]
  [slotJetAlg : ∀ e, Algebra k (slotJet e)]
  /-- The map `J_e → E_e` to the slot algebra. -/
  jetToSlot : ∀ e, DGCat.DGFunctor (DGCat.ofAlgebra (slotJet e)) (S.slotAlg e)
  /-- **Theorem 8.5(1)** (node III.15; X l.5454-5470): "`J_i → C_i → E_i` strict,
  `H_δ^0 E_i = J_i`". -/
  thm_8_5_1 : ∀ e, (jetToSlot e).IsStrict
  /-- The classical page algebra of seam `i`, finite étale over the localized ring of three
  squared-trace jets (Theorem 8.5(2)). -/
  seamClassical : Fin 8 → Type
  [seamClassicalRing : ∀ i, CommRing (seamClassical i)]
  [seamClassicalAlg : ∀ i, Algebra k (seamClassical i)]
  /-- The ordinary marked pants map `S → R_U` of Theorem 8.5(2) (X l.5470–5472). -/
  classicalToSeam : ∀ i, DGCat.DGFunctor (DGCat.ofAlgebra (seamClassical i)) (S.seamAlg i)
  thm_8_5_2 : ∀ i, (classicalToSeam i).IsStrict
  /-- The placed cuff algebras and their inclusion in the actual seam algebra. -/
  cuffAlgebra : Fin 4 → Finset (Fin 3) → DGCat k
  /-- Include the selected full collars into their actual seam algebra. -/
  cuffPlacement : ∀ i I, DGCat.DGFunctor (cuffAlgebra i I) (S.seamAlg (i.castLE (by decide)))
  /-- Place an incident slot on the cuff bank of the indicated pants. -/
  slotToCuffs : ∀ i j, DGCat.DGFunctor (S.slotAlg (pantsSlot i j)) (cuffAlgebra i Finset.univ)
  cuff_on_vacuum : ∀ i j,
    ((slotToCuffs i j).comp (cuffPlacement i Finset.univ)).comp (S.seamToR (i.castLE (by decide))) =
      S.slotToR (pantsSlot i j)
  /-- The coefficient of order one of the squared trace of the indicated slot
  holonomy (X l.5458–5469, 5551–5561). The equation uses the moving-wire
  coefficient in the ordinary vacuum realization. -/
  slotFirstJet : ∀ e, Handles.FirstJet (S.slotAlg e)
  /-- The empty object at which the geometric first-jet coefficient is read. -/
  slotVacuum : ∀ e, (S.slotAlg e).Obj
  slot_vacuum : ∀ e, (S.slotToR e).obj (slotVacuum e) = S.pt
  /-- The marked slot holonomy word in the exterior sweep theory. -/
  slotHolonomy : Fin 8 × Fin 8 → S.sweeps.Word
  slot_first_coefficient : ∀ e,
    let a := slotVacuum e
    HEq (((S.slotToR e).map a a).mapH
      (((S.slotAlg e).Hom a a).cls ((slotFirstJet e).cycle a) ((slotFirstJet e).closed a)))
      (S.locEnd.mapH (S.sweeps.vacuumCoeff (slotHolonomy (polygonSlotSeams e)) 1))
  /-- Read the first jet of an incident slot on the cuff bank. -/
  cuffFirstJet : ∀ i, Fin 3 → Unit → Handles.FirstJet (cuffAlgebra i Finset.univ)
  cuff_first_jet : ∀ i j,
    (slotFirstJet (pantsSlot i j)).PreservedBy (cuffFirstJet i j ()) (slotToCuffs i j)
  /-- The central extensions of the placed cuffs of each ordinary pants. -/
  boundary : ∀ i, Handles.BoundaryComparison _ _ (classicalToSeam (i.castLE (by decide)))
    (cuffPlacement i)
  /-- In the one-color proof for (13.1), invert the first jet of the first cuff
  in Table 1 on each pants. At A this is slot 3–0 (X l.5483–5487, 7954–7959). -/
  boundaryFirstJet : ∀ i, Handles.LocalizedBoundary (boundary i)
    (fun _ : Unit => (0 : Fin 3)) (cuffFirstJet i)
  /-- The joint ordinary squared-trace denominators at the two ordered cable legs
  (X l.5850–5855, 6076–6081). -/
  cableOrdinaryTests : Set (MvPolynomial (Fin 2) k)
  /-- The cable algebra `R_cab` as a module over the bigraded leg coefficients
  (X l.5850–5855). -/
  Rcab : (Handles.CableLegs.category cableOrdinaryTests).LeftModule
  /-- The cable vacuum unit, a cycle of bidegree `(0,0)` (X l.5975–5996). -/
  cabUnit : (Rcab.obj ()).V
  cabUnit_closed : (Rcab.obj ()).d cabUnit = 0
  cabUnit_deg : cabUnit ∈ (Rcab.obj ()).deg 0 0
  /-- **Proposition 9.3** (node III.18; X l.5840-6010): "`R_cab` and `cofib(J_legs → R_cab)`
  have relative bound zero over `J_legs` after localization". Lemma 10.5 (node III.20;
  X l.6314-6355) is the same statement for `R_c` over `J_c`. -/
  cableResolution : Handles.CableResolution
    (Rcab.ofElement () cabUnit cabUnit_closed cabUnit_deg)
  /-- The active meridian and longitude data of the signed matched chart
  (X l.6102–6104, 6124–6139). -/
  matchedActive : Handles.MatchedArcs.ActiveData k
  /-- The ordinary chart tests beyond framing and the two cable-leg tests
  (X l.6042–6052, 6140–6143). -/
  matchedTests : Set (MvPolynomial Handles.MatchedArcs.Coordinate k)
  /-- The final matched scalar ring is a domain (X l.6090–6098, 6169–6172). -/
  [afDomain : IsDomain (Handles.MatchedArcs.Ring matchedActive
    (Handles.MatchedArcs.cableTests cableOrdinaryTests matchedTests) true)]
  /-- Lemma 10.1: the squared polygon traces have nowhere vanishing differential;
  in particular they are not constants (X l.6095–6098). -/
  t_nonconstant : ∀ (j : Fin 4) (a : k), algebraMap k _ a ≠
    Handles.MatchedArcs.polygonCoeff matchedActive
      (Handles.MatchedArcs.cableTests cableOrdinaryTests matchedTests) true j 0
  /-- The finally localized vacuum algebra `R_f`. -/
  Rf : DGCat k
  /-- The final localization carries the original marked slot actions into Rf
  (X l.7975–7981, 7997–8014). -/
  vacuumToFinal : DGCat.DGFunctor S.R Rf
  /-- Its object. -/
  ptf : Rf.Obj
  /-- `N_f`: the first-jet localization of the polygon vacuum module (X l.6357-6358). -/
  Nf : Rf.RightModule
  /-- `K_f`: fractions on `K`. -/
  Kf : Rf.LeftModule
  /-- The empty filling in `K_f`. -/
  kOf : (Kf.obj ptf).V
  kOf_closed : (Kf.obj ptf).d kOf = 0
  kOf_deg : kOf ∈ (Kf.obj ptf).deg 0 0
  /-- The final localization `W^clv → W^fin` (X l.8165). -/
  fin : GComplex.Hom S.Wclv (DGCat.barTensor Nf Kf)
  /-- **Theorem 10.6**, first sentence, for `N` (node III.22; X l.6380, 6436-6445): "Both `N`
  and `N_f` have cohomology in `δ ≥ 0`." -/
  thm_10_6_N : S.N.CohGE 0
  /-- The shifted words of the normalized relative bar over `J_m` for
  `N = P ⊗_{E_m} (Q_H ⊗_B R_c)` (X l.6401, 6421-6434), after first-jet localization. -/
  word : Rf.Obj → ℕ → GComplex k
  /-- "Every shifted word is nonnegative, before and after first-jet localization"
  (X l.6435-6439). -/
  word_cohGE : ∀ c s, (word c s).CohGE 0
  /-- The bar skeleta of `N_f` (X l.6421-6422, 6445-6447). -/
  skel : ∀ c, GComplex.Filtration (Nf.obj c)
  skel_zero : ∀ c, GComplex.QuasiIsomorphic (word c 0) ((skel c).stage 0)
  skel_layer : ∀ c s, GComplex.QuasiIsomorphic (word c (s + 1))
    (GComplex.cone ((skel c).next s))
  /-- The map from `V_{0,f} = A_f ⊗_{J_c} R_c` to the length-zero skeleton (X l.6441-6444). -/
  v0 : GComplex.Hom (DGCat.barTensor
    (Handles.MatchedArcs.cableScalarModule matchedActive cableOrdinaryTests matchedTests true)
    Rcab) ((skel ptf).stage 0)
  /-- "A positive handle piece has zero lowest cohomology. Replacing `P` by `J_pol` likewise
  preserves the lowest cohomology because the polygon unit has cofiber of relative bound one.
  Thus the lowest cohomology of the shifted word comes from `V_s`" (X l.6439-6444), at
  `s = 0`: `H_δ^0(V_{0,f}) ↪ H_δ^0` of the length-zero skeleton. -/
  v0_lowest : ∀ η ∈ (DGCat.barTensor
    (Handles.MatchedArcs.cableScalarModule matchedActive cableOrdinaryTests matchedTests true)
    Rcab).Hδ 0, v0.mapH η = 0 → η = 0

attribute [instance] PolygonData.shRing PolygonData.shAlg PolygonData.slotJetRing
  PolygonData.slotJetAlg PolygonData.seamClassicalRing PolygonData.seamClassicalAlg

namespace PolygonData

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonData S)

/-- Theorem 8.5(3) for the actual cuff arrow of each pants (X l.5476–5487). -/
theorem thm_8_5_3 (i : Fin 4) : (M.boundaryFirstJet i).fullFirstJet.IsStrict :=
  (M.boundaryFirstJet i).strict

/-- The denominator in the full-boundary target is the image of the marked
moving-wire jet at the selected slot, through the ordinary cuff arrow and
the localization (X l.5458–5469, 5483–5487). -/
theorem boundary_slot_first_jet (i : Fin 4) :
    let L := M.boundaryFirstJet i
    let B := M.boundary i
    let place := (M.slotToCuffs i 0).comp (B.fullToSharp Finset.univ)
    (M.slotFirstJet (pantsSlot i 0)).PreservedBy (L.fullSquare.targetJets ())
      ((place.comp (B.sharpToR Finset.univ)).comp L.fullSquare.target) :=
  (((M.cuff_first_jet i 0).comp ((M.boundaryFirstJet i).placed_source ())).comp
    ((M.boundaryFirstJet i).fullSquare.preserves ())).comp
      ((M.boundaryFirstJet i).fullSquare.targetLocalization.preserves ())

open CategoryTheory Annular.DefectRealization in
/-- On a geometric fiber of the pants chart, a finite stage of the rational
degree-two defect of this polygon has a split cuff difference once the
marked holonomies imply rational invariance (X l.5615–5644). -/
theorem cuff_split_on_fiber
    (W : TauCeti.ComoduleCat k (ArcGroup.PGL2Arc k))
    (ι : W ⟶ M.annular.realization.cuffCoefficient) (hι : Function.Injective ι)
    (a b : ArcGroup.PGL2Arc k →ₐ[k] k)
    (density : CuffPairDense a b) :
    ∃ r : W × W →ₗ[k] W, ∀ x : W, r (cuffHolonomy W a x - x, cuffHolonomy W b x - x) = x :=
  M.annular.realization.cuff_split_on_fiber M.annular.thm_7_1_invariants W ι hι a b
    (fun _ => cuff_mem_fixed_of_dense W density)

/-- **Corollary 8.4**, "In particular every term with `p > 0` has relative lower bound at least
one" (node III.14; X l.5391-5393), in the form used in Section 13 (X l.8013-8016): the
inclusion `S_H → R_H` is strict. From the double filtration of Proposition 8.3 and the bounds
`n - p ≥ p ≥ 1` on its terms. -/
theorem cor_8_4 : M.classicalToHandle.IsStrict := fun _ =>
  ⟨Handles.positive_left_bound M.handle_filtration M.cor_8_4_layer, M.cor_8_4_right⟩

/-- Corollary 8.4 for any feasible positive index, before passing to the total comparison
(X l.5391–5393). The quantifier over every connective test module is preserved. -/
theorem cor_8_4_positive (p n : ℕ) (hp : 0 < p) (hn : 2 * p ≤ n) :
    (M.layer p n).HasRelativeBound 1 :=
  fun T hT => (M.cor_8_4_layer p n T hT).mono (Handles.positive_degree hp hn)

/-- The final scalar ring of the signed matched chart (X l.6090–6098). -/
abbrev Af : Type := Handles.MatchedArcs.Ring M.matchedActive
  (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) true

/-- The order-zero squared trace of the specified polygon (X l.6095–6098, 6451–6453). -/
noncomputable def t (j : Fin 4) : M.Af := Handles.MatchedArcs.polygonCoeff M.matchedActive
  (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) true j 0

/-- The derived scalar extension tests the cable over the actual graded leg map
(X l.6426–6432). -/
noncomputable abbrev afMod : (Handles.CableLegs.category M.cableOrdinaryTests).RightModule :=
  Handles.MatchedArcs.cableScalarModule M.matchedActive M.cableOrdinaryTests M.matchedTests true

/-- The cohomology class of a coefficient in the matched scalar module (X l.6447–6451). -/
noncomputable abbrev afCls : M.Af →ₗ[k] (M.afMod.obj ()).H :=
  Handles.MatchedArcs.cableScalarClass M.matchedActive M.cableOrdinaryTests M.matchedTests true

/-- The underlying ring of the cable coefficients (X l.5852–5855). -/
abbrev Jlegs : Type := Handles.CableLegs.Ring M.cableOrdinaryTests

/-- The pointed map from the graded regular module used for the cable cofiber
(X l.5854–5855, 5975–5996). -/
noncomputable def cabUnitMap : (Handles.CableLegs.regular M.cableOrdinaryTests).Hom M.Rcab :=
  M.Rcab.ofElement () M.cabUnit M.cabUnit_closed M.cabUnit_deg

/-- The pointed map takes the regular identity to the specified cable vacuum unit
(X l.5975–5996). -/
theorem cabUnitMap_id :
    (M.cabUnitMap.app ()).f ((Handles.CableLegs.category M.cableOrdinaryTests).id ()) =
      M.cabUnit := by
  rw [cabUnitMap, DGCat.LeftModule.ofElement_app, DGCat.LeftModule.id_actL]

/-- Acting by a leg's first coefficient on the specified cable unit produces an element
of bidegree `(-2,2)` (X l.5850–5855, 6066–6081). -/
theorem cabUnitMap_first_deg (i : Fin 2) :
    (M.cabUnitMap.app ()).f (Handles.CableLegs.coeff M.cableOrdinaryTests i 1) ∈
      (M.Rcab.obj ()).deg (-2) 2 :=
  (M.cabUnitMap.app ()).deg_le _ _ (Handles.CableLegs.coeff_deg _ i 1)

/-- Proposition 9.3's target and graded unit-cofiber bounds from the pointed tested
filtration (X l.6003–6010). -/
theorem prop_9_3 : M.Rcab.HasRelativeBound 0 ∧
    (DGCat.LeftModule.cone M.cabUnitMap).HasRelativeBound 0 :=
  M.cableResolution.bounds

/-- **Theorem 10.6**, first sentence, for `N_f` (node III.22; X l.6380, 6445): "Nonnegativity
of the layers proves both bounds on `N`." -/
theorem thm_10_6_Nf : M.Nf.CohGE 0 := fun c =>
  (M.skel c).cohGE (GComplex.CohGE.of_quasiIsomorphic (M.skel_zero c) (M.word_cohGE c 0))
    (fun s => GComplex.CohGE.of_quasiIsomorphic (M.skel_layer c s) (M.word_cohGE c (s + 1)))

/-- The first arrow `A_f → H_δ^0(V_{0,f})` of X l.6447-6448: pairing with the unit of the
cable algebra in bar length zero. -/
noncomputable def cableScal : M.Af →ₗ[k] (DGCat.barTensor M.afMod M.Rcab).H :=
  (DGCat.barPairWith M.afMod M.Rcab () M.cabUnit M.cabUnit_closed M.cabUnit_deg).mapH ∘ₗ
    M.afCls

/-- "The first arrow is injective because the cofiber of the cable unit has relative bound
zero over `J_c` (Proposition 9.3), so it still has no degree `-1` after extension to `A_f`"
(X l.6449-6450). -/
theorem cableScal_injective : Function.Injective M.cableScal := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hclass : Function.Injective M.afCls :=
    Handles.MatchedArcs.cableScalarClass_injective _ _ _ _
  exact (injective_iff_map_eq_zero M.afCls).mp hclass a
    (DGCat.LeftModule.pair_injective_of_cofiber_bound M.Rcab () M.cabUnit M.cabUnit_closed
      M.cabUnit_deg M.prop_9_3.2 M.afMod
      (Handles.MatchedArcs.cableScalarModule_cohGE _ _ _ _) (M.afCls a)
      (Handles.MatchedArcs.cableScalarClass_mem _ _ _ _ a) ha)

/-- The map of Theorem 10.6 from matched scalars to `H N_f` at bar length zero: the composite
`A_f → H_δ^0(V_{0,f}) → H_δ^0 N_f` of X l.6447-6448. -/
noncomputable def scal : M.Af →ₗ[k] (M.Nf.obj M.ptf).H :=
  ((M.skel M.ptf).incl 0).mapH ∘ₗ M.v0.mapH ∘ₗ M.cableScal

/-- **Theorem 10.6** (X l.6381-6383, proof l.6445-6451): "there is an injection of `A_f` in
`H_δ^0 N_f` at length zero, carrying `1` to the vacuum and powers of polygon squared traces to
their insertion on the vacuum." -/
theorem thm_10_6_degree (a : M.Af) : M.scal a ∈ (M.Nf.obj M.ptf).Hδ 0 :=
  GComplex.Hom.mapH_mem_Hδ _ (GComplex.Hom.mapH_mem_Hδ _
    (GComplex.Hom.mapH_mem_Hδ _ (Handles.MatchedArcs.cableScalarClass_mem _ _ _ _ a)))

theorem thm_10_6_injective : Function.Injective M.scal := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : M.v0.mapH (M.cableScal a) = 0 :=
    (M.skel M.ptf).incl_zero_injective
      (fun s => GComplex.CohGE.of_quasiIsomorphic (M.skel_layer M.ptf s)
        (M.word_cohGE M.ptf (s + 1))) _
      (GComplex.Hom.mapH_mem_Hδ _ (GComplex.Hom.mapH_mem_Hδ _
        (Handles.MatchedArcs.cableScalarClass_mem _ _ _ _ a))) ha
  exact (injective_iff_map_eq_zero M.cableScal).mp M.cableScal_injective a
    (M.v0_lowest _ (GComplex.Hom.mapH_mem_Hδ _
      (Handles.MatchedArcs.cableScalarClass_mem _ _ _ _ a)) h1)

end PolygonData

/-- **The polygon module and the final localization** (nodes III.12-III.22): the data of
`PolygonData` with the sign sectors of the seam-volume involution and the two statements that
refer to the scalar injection. -/
structure PolygonModule {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} (S : VacuumSewing G K pin) extends PolygonData S where
  /-- The splitting of `R_f`, `N_f`, `K_f` into the two eigen-sectors of the seam-volume
  involution `u` of (10.1) (nodes III.20, III.21, IV.11; X l.6359-6379, 8039-8094):
  `u = ∏ b_i / ∏ t_e` with `b_i² = ∏_{e ∋ i} t_e`, so `u² = 1`; `u` is central on the cohomology
  of the sewn algebra (X l.8050-8066), and "splitting the regular module by the `p_χ` splits
  its endomorphism algebra ... each algebra from `F₁` through `F₂` to `R` splits into these
  factors" (X l.8068-8072). In one colour there is one sign; `true` is the positive sector.

  The involution is recorded through the splitting it induces, an algebra-level datum
  compatible with the module actions, and not as a linear involution of a single cohomology
  group (review item 3). -/
  sectors : DGCat.SectorSplitting Rf Nf Kf
  /-- A representative of the normalized seam-volume class at every object
  (X l.8050–8066). Its identification with the seam sheets divided by the
  ordinary slot traces is part of the geometric model. -/
  volume : ∀ a, (Rf.Hom a a).V
  volume_closed : ∀ a, (Rf.Hom a a).d (volume a) = 0
  volume_degree : ∀ a, volume a ∈ (Rf.Hom a a).deg 0 0
  /-- The prescribed sector projection sends the normalized volume to the
  corresponding sign, on cohomology (X l.8068–8094). This condition is read
  in the compatible sewn models, including after scalar extension. -/
  volume_proj : ∀ χ a, let D := sectors.alg χ
    let b := (sectors.proj χ).obj a
    ∃ w, (D.Hom b b).d w = ((sectors.proj χ).map a a).f (volume a) -
      (if χ then (1 : k) else -1) • D.id b
  /-- Theorem 10.6 (X l.6383-6384, 6498-6523): "This image belongs to the positive seam-volume
  sector." -/
  thm_10_6_positive : ∀ a, ((sectors.toRight false).app ptf).mapH (toPolygonData.scal a) = 0
  /-- The localization `N → N_f` at the base objects (X l.6357-6358). -/
  locN : GComplex.Hom (S.N.obj S.pt) (Nf.obj ptf)
  /-- **The final localization is the localization of the two factors** (X l.8165, 8170-8171:
  "both they and the localization maps preserve the units"): on a length-zero class paired
  with the empty filling, `W^clv → W^fin` localizes the polygon coefficient and sends `k_O` to
  its image `k_O ∈ K_f`. -/
  fin_pair : ∀ (n : (S.N.obj S.pt).V) (hn : (S.N.obj S.pt).d n = 0),
    fin.mapH (DGCat.barClass S.N S.Kmod S.pt n S.kO hn S.kO_closed S.kO_deg) =
      (DGCat.barPairWith Nf Kf ptf kOf kOf_closed kOf_deg).mapH
        (locN.mapH ((S.N.obj S.pt).cls n hn))
  /-- Adding one pair in the polygon-0 cap of the localized positive coefficient
  (X l.6381-6383, 6451-6453, 8171-8172). This local insertion is still construction data. -/
  polygonPair : (Nf.obj ptf).H →ₗ[k] (Nf.obj ptf).H
  /-- Final localization and exterior pasting intertwine insertion in the untouched cap
  (X l.8170-8171). Retaining the coefficient is essential; fixing its empty vector alone
  does not imply this identity. -/
  loc_cap_pair : (locN.mapH ∘ₗ S.capToN.mapH) ∘ₗ S.polygonCap.pair.mapH =
    polygonPair ∘ₗ (locN.mapH ∘ₗ S.capToN.mapH)
  /-- Theorem 10.6's vacuum normalization (X l.6381-6382, 6451-6452). -/
  scalar_empty : locN.mapH (S.capToN.mapH (S.polygonCap.cls 0)) = toPolygonData.scal 1
  /-- Theorem 10.6's single-pair normalization: the squared polygon trace acts by the local
  paired torus insertion (X l.6381-6383, 6451-6453). Powers will be proved by induction. -/
  scalar_pair : ∀ a : toPolygonData.Af,
    polygonPair (toPolygonData.scal a) = toPolygonData.scal (toPolygonData.t 0 * a)

namespace PolygonModule

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonModule S)

/-- The final scalar ring of the polygon coefficient (X l.6090–6098). -/
abbrev Af : Type := M.toPolygonData.Af

/-- The order-zero squared trace on the final scalar chart (X l.6095–6098). -/
noncomputable abbrev t (j : Fin 4) : M.Af := M.toPolygonData.t j

/-- The normalized geometric volume as a cohomology class (X l.8050–8066). -/
def volumeClass (a : M.Rf.Obj) : (M.Rf.Hom a a).H :=
  (M.Rf.Hom a a).cls (M.volume a) (M.volume_closed a)

/-- The sign boundary in the final polygon model identifies its Hom and
endpoint projections via the sheet projector theorems (X l.8081–8086). -/
theorem sectors_readsVolume : M.sectors.ReadsVolume M.volumeClass := by
  intro χ a
  let D := M.sectors.alg χ
  let F := M.sectors.proj χ
  let b := F.obj a
  let s : k := if χ then 1 else -1
  have hs : (D.Hom b b).d (s • D.id b) = 0 := by rw [map_smul, D.id_closed, smul_zero]
  obtain ⟨w, hw⟩ := M.volume_proj χ a
  exact (D.Hom b b).cls_eq_of_sub_eq_d ((F.map a a).map_closed (M.volume_closed a)) hs w hw

/-- The scalar normalization computes all parallel-pair insertions, by induction on the
number of pairs (Theorem 10.6; X l.6451-6453, 8171-8172). This replaces an independent
assumption about every power. -/
theorem thm_10_6_torus (j : ℕ) :
    M.locN.mapH ((S.N.obj S.pt).cls (S.torusN j) (S.torusN_closed j)) =
      M.scal (M.t 0 ^ j) := by
  simpa only [LinearMap.comp_apply,
    S.polygonCap.map_cls S.capToN j (S.torusN_closed j), VacuumSewing.torusN]
    using S.polygonCap.map_cls_eq_powers (M.locN.mapH ∘ₗ S.capToN.mapH)
      M.polygonPair M.scal (M.t 0) M.scalar_empty M.loc_cap_pair M.scalar_pair j

/-- Node G.1, second half (X l.8170-8173): "The vertical comparisons act away from the cap, and
both they and the localization maps preserve the units. By Theorem 10.6 this insertion in the
polygon coefficient is `t^j`, paired with `k_O` on the other side." -/
theorem fin_torus (j : ℕ) :
    M.fin.mapH (DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j) S.kO_closed
        S.kO_deg) =
      (DGCat.barPairWith M.Nf M.Kf M.ptf M.kOf M.kOf_closed M.kOf_deg).mapH
        (M.scal (M.t 0 ^ j)) := by
  rw [M.fin_pair, M.thm_10_6_torus]

/-- The complex `W^fin = N_f ⊗^L_{R_f} K_f` (X l.308-310, 8134). -/
noncomputable abbrev Wfin : GComplex k := DGCat.barTensor M.Nf M.Kf

/-- Sewing with the empty filling `k_O`: `H N_f → H W^fin` at bar length zero (X l.320-322). -/
noncomputable def sewKO : (M.Nf.obj M.ptf).H →ₗ[k] M.Wfin.H :=
  (DGCat.barPairWith M.Nf M.Kf M.ptf M.kOf M.kOf_closed M.kOf_deg).mapH

/-- The map `A_f → H W^fin` of X l.320-322. -/
noncomputable def scalFin : M.Af →ₗ[k] M.Wfin.H := M.sewKO ∘ₗ M.scal

/-- "By Lemma 10.1, `t` has nonzero differential on the smooth ordinary chart. In
characteristic zero it is therefore transcendental over the constants" (X l.8176-8178). -/
theorem t_transcendental [IsAlgClosed k] (j : Fin 4) : Transcendental k (M.t j) := by
  let := M.afDomain
  intro halg
  obtain ⟨a, ha⟩ := algebraMap_surjective_of_isAlgebraic (M.t j) halg
  exact M.t_nonconstant j a ha

/-- "Its powers remain linearly independent in the domain of jets and after localization"
(X l.8178-8180). -/
theorem t_pow_linearIndependent [IsAlgClosed k] :
    LinearIndependent k (fun j : ℕ => M.t 0 ^ j) := by
  let := M.afDomain
  exact linearIndependent_pow_of_transcendental (M.t 0) (M.t_transcendental 0)

end PolygonModule

end ExoticS4
