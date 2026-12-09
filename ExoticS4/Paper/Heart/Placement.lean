/-
Paper X, Section 7: Proposition 7.2(3) and the collar blocks of Proposition 7.3.
-/
module

public import ExoticS4.Paper.Heart.Statement
public import ExoticS4.Lib.Homological.DGCat.ConeComposition

/-!
# The placement cofiber and the collar blocks

`Heart/Statement.lean` states Propositions X:7.2(1), X:7.2(2) and the first paragraph of
Proposition X:7.3. This file states the two remaining clauses about placement functors, as
hypotheses on a dg functor, and proves what they give for the simples.

* `DGCat.PlacementCofiber F pure`: **Proposition X:7.2(3)** (X 3952–3954). "For products of
  pure labels on fixed disjoint axes with fixed signed degrees, the map from the tensor
  product of their annular Homs to the Hom of their placements has cofiber in `δ ≥ 1`." Here
  `F : A → C` is the placement functor and `A` stands for the tensor product of the annular
  categories of the axes. The tensor product is not constructed: the statement only uses the
  Hom complexes of `A`.
* `DGCat.CollarBlocks`: **Proposition X:7.3, second paragraph** (X 4206–4213). The blocks,
  their placement functors, the cofiber bound "On products of pure labels its Hom comparison
  has cofiber in `δ ≥ 1`" within a block and across blocks, generation, and the retraction of
  the identity of a block through the regular module.

Proved from the hypotheses:

* `PlacementCofiber.exists_of_mem_Hδ`, `PlacementCofiber.eq_zero_of_mapH`: placement is an
  isomorphism on `H_δ^m` for `m ≤ 0` and injective on `H_δ^1` ("an isomorphism on `H_δ^0` and
  an injection on `H_δ^1`", X 4284–4285).
* `SimpleLabels.of_placement`: Proposition X:7.2(2) for the placed labels follows from the
  same statement in `A` and Proposition X:7.2(3).
* `CollarBlocks.simpleLabels`: Proposition X:7.2(2) for the simples of all blocks at once
  ("also across different systems of axes", X 3949–3950), from the statement in each block.

Two simplifications in `CollarBlocks`, both weaker than the text. The retraction is stated
objectwise on cohomology classes, without its naturality and without linearity over the
collar categories. Of "their adjoints" (X 4212–4213) only right adjoints are stated, as
quasi-isomorphisms of Hom complexes.
-/

@[expose] public section

namespace ExoticS4

namespace DGCat

variable {k : Type} [Field k] {A C : DGCat k}

/-- **Proposition X:7.2(3)** (X 3952–3954): on pure labels, the map from the Hom complex of
`A` (the tensor product of the annular Homs) to the Hom complex of the placements has cofiber
in `δ ≥ 1`. -/
structure PlacementCofiber (F : A.DGFunctor C) (pure : A.Obj → Prop) : Prop where
  cofiber : ∀ a b, pure a → pure b → (GComplex.cone (F.map a b)).CohGE 1

namespace PlacementCofiber

variable {F : A.DGFunctor C} {pure : A.Obj → Prop} (P : PlacementCofiber F pure)
include P

/-- Placement is surjective on `H_δ^m` for `m ≤ 0`. -/
theorem exists_of_mem_Hδ {a b : A.Obj} (ha : pure a) (hb : pure b) {m : ℤ} (hm : m < 1)
    {η : (C.Hom (F.obj a) (F.obj b)).H} (hη : η ∈ (C.Hom (F.obj a) (F.obj b)).Hδ m) :
    ∃ ξ ∈ (A.Hom a b).Hδ m, (F.map a b).mapH ξ = η :=
  (F.map a b).surjectiveBelow_of_cone (P.cofiber a b ha hb) hm hη

/-- Placement is injective on `H_δ^m` for `m ≤ 1`. -/
theorem eq_zero_of_mapH {a b : A.Obj} (ha : pure a) (hb : pure b) {m : ℤ} (hm : m ≤ 1)
    {ξ : (A.Hom a b).H} (hξ : ξ ∈ (A.Hom a b).Hδ m) (h0 : (F.map a b).mapH ξ = 0) : ξ = 0 :=
  GComplex.injective_of_cone_cohGE (F.map a b) ((P.cofiber a b ha hb).mono hm) ξ hξ h0

/-- The placement of a complex with no classes in `δ = m ≤ 0` has none either. -/
theorem Hδ_eq_bot {a b : A.Obj} (ha : pure a) (hb : pure b) {m : ℤ} (hm : m < 1)
    (h : (A.Hom a b).Hδ m = ⊥) : (C.Hom (F.obj a) (F.obj b)).Hδ m = ⊥ := by
  rw [eq_bot_iff]
  intro η hη
  obtain ⟨ξ, hξ, rfl⟩ := P.exists_of_mem_Hδ ha hb hm hη
  rw [h, Submodule.mem_bot] at hξ
  rw [hξ, map_zero]
  exact zero_mem _

end PlacementCofiber

/-- The identity class is placed on the identity class. -/
theorem DGFunctor.mapH_cls_id (F : A.DGFunctor C) (a : A.Obj) :
    (F.map a a).mapH ((A.Hom a a).cls (A.id a) (A.id_closed a)) =
      (C.Hom (F.obj a) (F.obj a)).cls (C.id (F.obj a)) (C.id_closed (F.obj a)) := by
  rw [GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (F.map_id a)

/-- **Proposition X:7.2(2) for placed labels**, from the statement before placement and
Proposition X:7.2(3). -/
theorem SimpleLabels.of_placement {ι : Type} {L : ι → A.Obj} (S : A.SimpleLabels L)
    {F : A.DGFunctor C} {pure : A.Obj → Prop} (P : PlacementCofiber F pure)
    (hL : ∀ μ, pure (L μ)) : C.SimpleLabels fun μ => F.obj (L μ) where
  lower μ ν m hm := P.Hδ_eq_bot (hL μ) (hL ν) (by omega) (S.lower μ ν m hm)
  boundary μ ν h q hhq hq := by
    rw [eq_bot_iff]
    intro η hη
    have hη0 := (C.Hom (F.obj (L μ)) (F.obj (L ν))).Hdeg_le_Hδ hhq hη
    obtain ⟨ξ, hξ, rfl⟩ := P.exists_of_mem_Hδ (hL μ) (hL ν) (by omega) hη0
    rw [GComplex.Hδ_zero_eq_Hdeg _ (S.boundary μ ν)] at hξ
    have hF := (F.map (L μ) (L ν)).mapH_mem_Hdeg hξ
    refine (Submodule.mem_bot k).2 (GComplex.eq_zero_of_HProj_eq_zero _ hη0 fun p _ => ?_)
    by_cases hp : p = (0, 0)
    · subst hp
      exact GComplex.HProj_of_mem_ne _ (r := (h, q)) (fun e => hq (congrArg Prod.snd e)) hη
    · exact GComplex.HProj_of_mem_ne _ (r := (0, 0)) (fun e => hp e.symm) hF
  scalar μ := by
    refine le_antisymm (fun η hη => ?_) ?_
    · obtain ⟨ξ, hξ, rfl⟩ := P.exists_of_mem_Hδ (hL μ) (hL μ) (by omega)
        ((C.Hom (F.obj (L μ)) (F.obj (L μ))).Hdeg_le_Hδ (zero_add 0) hη)
      obtain ⟨c, rfl⟩ := S.exists_smul_id μ hξ
      rw [map_smul, F.mapH_cls_id]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact GComplex.cls_mem_Hdeg _ _ (C.id_deg _)
  id_ne_zero μ h0 := by
    rw [← F.mapH_cls_id] at h0
    exact S.id_ne_zero μ (P.eq_zero_of_mapH (hL μ) (hL μ) (by omega)
      ((A.Hom (L μ) (L μ)).Hdeg_le_Hδ (zero_add 0)
        (GComplex.cls_mem_Hdeg _ _ (A.id_deg _))) h0)
  orthogonal μ ν hne := by
    rw [eq_bot_iff]
    refine ((C.Hom (F.obj (L μ)) (F.obj (L ν))).Hdeg_le_Hδ (zero_add 0)).trans (le_of_eq ?_)
    exact P.Hδ_eq_bot (hL μ) (hL ν) (by omega) (S.Hδ_zero_eq_bot hne)

/-- **Proposition X:7.3, second paragraph** (X 4206–4213): "Select some boundary collars. Fix
all simple labels away from them and the parities at the selected collars, subject to the
lifting condition. Take the tensor product of the selected annular categories in the
corresponding checkerboard sectors as one block. The direct sum of the placement functors
from these blocks generates the surface category. On products of pure labels its Hom
comparison has cofiber in `δ ≥ 1`. As a module for the tensor product of the winding-zero
collar categories, the identity of each block is a retract of a composite through the
regular module. The two functors in this composite and their adjoints preserve pure
labels." -/
structure CollarBlocks (C : DGCat k) (β : Type) where
  /-- The block: the tensor product of the selected annular categories in fixed sectors. -/
  block : β → DGCat k
  /-- The placement functor of a block, with the fixed simple labels away from the collars. -/
  place : ∀ b, (block b).DGFunctor C
  /-- The products of pure labels of a block. -/
  pure : ∀ b, (block b).Obj → Prop
  /-- The Hom comparison within a block has cofiber in `δ ≥ 1`. -/
  cofiber : ∀ b, PlacementCofiber (place b) (pure b)
  /-- The Hom comparison across blocks: the source of the direct sum has no morphisms between
  different blocks, so the cofiber is the Hom complex of the placements ("outside a common
  block degree-zero Hom vanishes", X 4281). -/
  cross : ∀ b b', b ≠ b' → ∀ x y, pure b x → pure b' y →
    (C.Hom ((place b).obj x) ((place b').obj y)).CohGE 1
  /-- "The direct sum of the placement functors from these blocks generates the surface
  category": a right module that is acyclic on the placed pure labels is acyclic. -/
  generates : ∀ M : C.RightModule, (∀ b x, pure b x → ((M.obj ((place b).obj x)).Acyclic)) →
    ∀ c, (M.obj c).Acyclic
  /-- The tensor product of the winding-zero collar categories. -/
  collar : β → DGCat k
  /-- The pure labels of the collar categories. -/
  collarPure : ∀ b, (collar b).Obj → Prop
  /-- The first functor of the composite through the regular module. -/
  toRegular : ∀ b, (block b).DGFunctor (collar b)
  /-- The second functor of the composite. -/
  fromRegular : ∀ b, (collar b).DGFunctor (block b)
  /-- The inclusion of an object in the composite. -/
  incl : ∀ b x, ((block b).Hom x ((fromRegular b).obj ((toRegular b).obj x))).V
  /-- The retraction of the composite onto an object. -/
  retr : ∀ b x, ((block b).Hom ((fromRegular b).obj ((toRegular b).obj x)) x).V
  incl_closed : ∀ b x, ((block b).Hom x ((fromRegular b).obj ((toRegular b).obj x))).d
    (incl b x) = 0
  incl_deg : ∀ b x, incl b x ∈
    ((block b).Hom x ((fromRegular b).obj ((toRegular b).obj x))).deg 0 0
  retr_closed : ∀ b x, ((block b).Hom ((fromRegular b).obj ((toRegular b).obj x)) x).d
    (retr b x) = 0
  retr_deg : ∀ b x, retr b x ∈
    ((block b).Hom ((fromRegular b).obj ((toRegular b).obj x)) x).deg 0 0
  /-- "the identity of each block is a retract of a composite through the regular module",
  on cohomology classes. -/
  retract : ∀ b x, ∃ w, ((block b).Hom x x).d w =
    (block b).compL x _ x (retr b x) (incl b x) - (block b).id x
  toRegular_pure : ∀ b x, pure b x → collarPure b ((toRegular b).obj x)
  fromRegular_pure : ∀ b y, collarPure b y → pure b ((fromRegular b).obj y)
  /-- The right adjoint of the first functor. -/
  toRegularAdj : ∀ b, (collar b).DGFunctor (block b)
  /-- The right adjoint of the second functor. -/
  fromRegularAdj : ∀ b, (block b).DGFunctor (collar b)
  toRegular_adj : ∀ b x y, GComplex.QuasiIsomorphic ((collar b).Hom ((toRegular b).obj x) y)
    ((block b).Hom x ((toRegularAdj b).obj y))
  fromRegular_adj : ∀ b y x, GComplex.QuasiIsomorphic
    ((block b).Hom ((fromRegular b).obj y) x) ((collar b).Hom y ((fromRegularAdj b).obj x))
  toRegularAdj_pure : ∀ b y, collarPure b y → pure b ((toRegularAdj b).obj y)
  fromRegularAdj_pure : ∀ b x, pure b x → collarPure b ((fromRegularAdj b).obj x)

/-- **Proposition X:7.2(2) across blocks** ("also across different systems of axes",
X 3949–3950): if the simples of every block satisfy Proposition X:7.2(2) in the block, their
placements satisfy it in the surface category. -/
theorem CollarBlocks.simpleLabels {β : Type} (B : CollarBlocks C β) {ι : β → Type}
    {L : ∀ b, ι b → (B.block b).Obj} (S : ∀ b, (B.block b).SimpleLabels (L b))
    (hL : ∀ b μ, B.pure b (L b μ)) :
    C.SimpleLabels fun x : Σ b, ι b => (B.place x.1).obj (L x.1 x.2) where
  lower := by
    rintro ⟨b, μ⟩ ⟨b', ν⟩
    by_cases hb : b = b'
    · subst hb
      exact ((S b).of_placement (B.cofiber b) (hL b)).lower μ ν
    · exact (B.cross b b' hb _ _ (hL b μ) (hL b' ν)).mono (by omega)
  boundary := by
    rintro ⟨b, μ⟩ ⟨b', ν⟩ h q hhq hq
    by_cases hb : b = b'
    · subst hb
      exact ((S b).of_placement (B.cofiber b) (hL b)).boundary μ ν h q hhq hq
    · exact (B.cross b b' hb _ _ (hL b μ) (hL b' ν)).Hdeg_eq_bot (by omega)
  scalar := by
    rintro ⟨b, μ⟩
    exact ((S b).of_placement (B.cofiber b) (hL b)).scalar μ
  id_ne_zero := by
    rintro ⟨b, μ⟩
    exact ((S b).of_placement (B.cofiber b) (hL b)).id_ne_zero μ
  orthogonal := by
    rintro ⟨b, μ⟩ ⟨b', ν⟩ hne
    by_cases hb : b = b'
    · subst hb
      exact ((S b).of_placement (B.cofiber b) (hL b)).orthogonal μ ν fun e => hne (by rw [e])
    · exact (B.cross b b' hb _ _ (hL b μ) (hL b' ν)).Hdeg_eq_bot (by omega)

end DGCat

end ExoticS4
