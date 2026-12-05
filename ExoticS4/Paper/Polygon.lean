/-
Paper X, Part III, Sections 8-10: handles, the cable space and the polygon module.
-/
module

public import ExoticS4.Paper.Sewing
public import ExoticS4.Paper.Annular
public import ExoticS4.Lib.Algebra.Toolkit
public import ExoticS4.Lib.Homological.Survival

/-!
# Handles and the polygon module (paper X, Sections 8-10)

`PolygonModule S` is the structure parameter for the final (first-jet) localization
`W^fin = N_f ⊗^L_{R_f} K_f` of the vacuum sewing `S`, the ring `A_f` of matched scalars and its
injection into `H_δ^0 N_f` (Theorem 10.6). Blueprint nodes III.12-III.22.

**Interface warnings.**
* Jet rings and arc spaces of character varieties are not formalized; `Af`, `SH`, `slotJet`,
  `Jlegs` are carriers with ring structures, and the comparison maps are dg functors from
  `DGCat.ofAlgebra`.
* Corollary 8.4 and Theorem 8.5(2),(3) are stated in the paper as bounds `n - p` on the layers
  of a double filtration (X l.5388-5405, 5471-5721); they are recorded as strictness of the
  classical comparison, which is how Section 13 uses them (X l.7989-8038).
* "The cleaved description gives `N = P ⊗_{E_m} (Q_H ⊗_B R_c)`" (X l.6401) is asserted where
  it is used; the structure has no field for it.
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k]

/-- **The polygon module and the final localization** (nodes III.12-III.22). -/
structure PolygonModule {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} (S : VacuumSewing G K pin) where
  /-- The annular theory (Theorem 7.1), whose defect `D` gives the coefficient object of
  Proposition 8.1 and Lemma 8.2 (node III.12; X l.4971-5073): "`H^*(D_+)` vanishes below
  degree 2, `M = H²(D_+)` has no invariants". -/
  annular : AnnularTheory k
  /-- The layers `(p, n)` of the double filtration of the vertical vacuum complexes
  (**Proposition 8.3**, node III.13; X l.5155-5249). -/
  layer : ℕ → ℕ → GComplex k
  /-- The graph estimate (8.2) (node III.14; X l.5250-5387): the layer `(p, n)` is in
  `δ ≥ n - p`. -/
  graph_estimate : ∀ p n : ℕ, (layer p n).CohGE ((n : ℤ) - p)
  /-- The arc ring `S_H` of the free-pair character variety of the handles (Corollary 8.4). -/
  SH : Type
  [shRing : CommRing SH]
  [shAlg : Algebra k SH]
  /-- The handle algebra at the exterior vacuum. -/
  handleAlg : DGCat k
  /-- The inclusion `S_H → R_H`. -/
  classicalToHandle : DGCat.DGFunctor (DGCat.ofAlgebra SH) handleAlg
  /-- **Corollary 8.4** (node III.14; X l.5388-5405): "classical term is the arc ring `S_H`;
  `(p, n)` terms have relative bound `n - p` over `S_H`". -/
  cor_8_4 : classicalToHandle.IsStrict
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
  /-- The seam algebras after inverting the first jets. -/
  seamAlgF : Fin 8 → DGCat k
  /-- The map `S → R_U`. -/
  classicalToSeam : ∀ i, DGCat.DGFunctor (DGCat.ofAlgebra (seamClassical i)) (seamAlgF i)
  /-- **Theorem 8.5(2),(3)** (node III.16; X l.5471-5721): "`S → R_U` strict for pants;
  full-boundary strictness after inverting first jets". -/
  thm_8_5_3 : ∀ i, (classicalToSeam i).IsStrict
  /-- The counit filtration of the sewing complex by representables (Lemma 9.1,
  **Proposition 9.2**, node III.17; X l.5762-5839). -/
  sewingLayer : ℕ → S.R.RightModule
  prop_9_2 : ∀ n, (sewingLayer n).CohGE 0
  /-- The ring `J_legs` of leg jets of the cable space. -/
  Jlegs : Type
  [jlegsRing : CommRing Jlegs]
  [jlegsAlg : Algebra k Jlegs]
  /-- The cable algebra `R_cab` as a module over `J_legs`. -/
  Rcab : (DGCat.ofAlgebra (k := k) Jlegs).LeftModule
  /-- The unit of `R_cab`. -/
  cabUnit : (Rcab.obj ()).V
  cabUnit_closed : (Rcab.obj ()).d cabUnit = 0
  cabUnit_deg : cabUnit ∈ (Rcab.obj ()).deg 0 0
  /-- **Proposition 9.3** (node III.18; X l.5840-6010): "`R_cab` and `cofib(J_legs → R_cab)`
  have relative bound zero over `J_legs` after localization". Lemma 10.5 (node III.20;
  X l.6314-6355) is the same statement for `R_c` over `J_c`. -/
  prop_9_3 : Rcab.HasRelativeBound 0 ∧
    (DGCat.LeftModule.cone
      (Rcab.ofElement () cabUnit cabUnit_closed cabUnit_deg)).HasRelativeBound 0
  /-- The localized ring `A_f` of functions on arcs of matched holonomies, with the first jets
  of the four polygon traces inverted (X l.311-315, Lemma 10.1). -/
  Af : Type
  [afRing : CommRing Af]
  [afAlg : Algebra k Af]
  /-- **Lemma 10.1** (node III.19; X l.6090-6177): `A` "is discrete, a domain". -/
  [afDomain : IsDomain Af]
  /-- The ordinary (order zero) squared trace of polygon `j`. -/
  t : Fin 4 → Af
  /-- Lemma 10.1: "squared polygon traces have nowhere vanishing differential"; in particular
  they are not constants. -/
  t_nonconstant : ∀ (j : Fin 4) (a : k), algebraMap k Af a ≠ t j
  /-- The finally localized vacuum algebra `R_f`. -/
  Rf : DGCat k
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
  /-- **Theorem 10.6**, first sentence (node III.22; X l.6380): "Both `N` and `N_f` have
  cohomology in `δ ≥ 0`." -/
  thm_10_6_N : S.N.CohGE 0
  thm_10_6_Nf : Nf.CohGE 0
  /-- The map of Theorem 10.6 from matched scalars to `H N_f` at bar length zero. -/
  scal : Af →ₗ[k] (Nf.obj ptf).H
  /-- **Theorem 10.6** (X l.6381-6383): "there is an injection of `A_f` in `H_δ^0 N_f` at length
  zero, carrying `1` to the vacuum and powers of polygon squared traces to their insertion on
  the vacuum." -/
  thm_10_6_injective : Function.Injective scal
  thm_10_6_degree : ∀ a, scal a ∈ (Nf.obj ptf).Hδ 0
  /-- Theorem 10.6 (X l.6383-6384, 6498-6523): "This image belongs to the positive seam-volume
  sector." -/
  thm_10_6_positive : ∀ a, ((sectors.toRight false).app ptf).mapH (scal a) = 0
  /-- Node G.1, second half (X l.8171-8173): "By Theorem 10.6 this insertion in the polygon
  coefficient is `t^j`, paired with `k_O` on the other side." -/
  fin_torus : ∀ j : ℕ,
    fin.mapH (DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j) S.kO_closed
        S.kO_deg) =
      (DGCat.barPairWith Nf Kf ptf kOf kOf_closed kOf_deg).mapH (scal (t 0 ^ j))

attribute [instance] PolygonModule.shRing PolygonModule.shAlg PolygonModule.slotJetRing
  PolygonModule.slotJetAlg PolygonModule.seamClassicalRing PolygonModule.seamClassicalAlg
  PolygonModule.jlegsRing PolygonModule.jlegsAlg PolygonModule.afRing PolygonModule.afAlg
  PolygonModule.afDomain

namespace PolygonModule

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (M : PolygonModule S)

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
  intro halg
  obtain ⟨a, ha⟩ := algebraMap_surjective_of_isAlgebraic (M.t j) halg
  exact M.t_nonconstant j a ha

/-- "Its powers remain linearly independent in the domain of jets and after localization"
(X l.8178-8180). -/
theorem t_pow_linearIndependent [IsAlgClosed k] :
    LinearIndependent k (fun j : ℕ => M.t 0 ^ j) :=
  linearIndependent_pow_of_transcendental (M.t 0) (M.t_transcendental 0)

end PolygonModule

end ExoticS4
