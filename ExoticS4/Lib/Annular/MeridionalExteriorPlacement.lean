module

public import ExoticS4.Lib.Annular.MeridionalLiftSewing
public import ExoticS4.Lib.Annular.MeridionalCoreLift

/-!
# Placing lifted movie germs in a fixed meridional exterior

F 233–236 and 358–368 use insertion into a parametrized interior region.
We glue the input and exterior movie along their common marked boundary.
This operates on the defining map, support and integral trivialization. The
coherent disk action would additionally have to evaluate these placements
on Hom chains.
-/

public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open Set Topology
open scoped unitInterval

namespace ExteriorPlacement

variable {V Y : Type} [TopologicalSpace V] [TopologicalSpace Y]
  [CompactSpace V] [CompactSpace Y] [T2Space Y]
  {T : ThomModel} (e : C(V, Y))

/-- The exterior keeps the boundary of the parametrized input (F 313–324, 358–365).
A disjoint union of input regions can be used as the source of the placement. -/
@[expose] def exterior := (interior (range e))ᶜ

instance : CompactSpace (exterior e) :=
  isCompact_iff_compactSpace.mp isOpen_interior.isClosed_compl.isCompact

/-- The parametrization extended through movie time (F 233–236, 578–586). -/
@[expose] def input : C(I × V, I × Y) := (ContinuousMap.id I).prodMap e

/-- The retained movie exterior in its original ambient manifold (F 358–368). -/
@[expose] def outside : C(I × exterior e, I × Y) :=
  (ContinuousMap.id I).prodMap ⟨Subtype.val, continuous_subtypeVal⟩

variable (E : LiftedGerm T (I × exterior e)) (D : LiftedGerm T (I × V))

/-- Match the marked data wherever the input meets its exterior (F 223–236).
The ordered normal map, collapse, and every point of the Thom path participate. -/
def Matches : Prop := ∀ t v (hv : e v ∈ exterior e),
  E.readingAt (t, ⟨e v, hv⟩) = D.readingAt (t, v)

private def Domain : Bool → Type
  | false => I × exterior e
  | true => I × V

private instance (b : Bool) : TopologicalSpace (Domain e b) :=
  match b with
  | false => inferInstanceAs (TopologicalSpace (I × exterior e))
  | true => inferInstanceAs (TopologicalSpace (I × V))

private instance (b : Bool) : CompactSpace (Domain e b) :=
  match b with
  | false => inferInstanceAs (CompactSpace (I × exterior e))
  | true => inferInstanceAs (CompactSpace (I × V))

/-- Insert any marked movie matching the retained exterior. The output is
uniquely characterized by both physical restrictions (F 358–368). -/
theorem existsUnique_insert (hinj : Function.Injective e) (h : Matches e E D) :
    ∃! G : LiftedGerm T (I × Y), G.pullback (outside e) = E ∧ G.pullback (input e) = D := by
  let f : (b : Bool) → C(Domain e b, I × Y)
    | false => outside e
    | true => input e
  let M : (b : Bool) → LiftedGerm T (Domain e b)
    | false => E
    | true => D
  have hc : Continuous (fun a : Σ b, Domain e b => f a.1 a.2) :=
    continuous_sigma fun b => (f b).continuous
  have cover : Function.Surjective (fun a : Σ b, Domain e b => f a.1 a.2) := by
    rintro ⟨t, y⟩
    by_cases hy : y ∈ exterior e
    · exact ⟨⟨false, t, y, hy⟩, rfl⟩
    · obtain ⟨v, hv⟩ := interior_subset (Classical.not_not.mp hy : y ∈ interior (range e))
      exact ⟨⟨true, t, v⟩, Prod.ext rfl hv⟩
  have cross (u : I × exterior e) (v : I × V) (eqn : outside e u = input e v) :
      E.readingAt u = D.readingAt v :=
    have eqt : u.1 = v.1 := congrArg Prod.fst eqn
    have eqx : u.2.val = e v.2 := congrArg Prod.snd eqn
    let hv := eqx ▸ u.2.property
    (congrArg E.readingAt (Prod.ext eqt (Subtype.ext eqx) : u = (v.1, ⟨e v.2, hv⟩))).trans
      (h _ _ hv)
  have same (i j : Bool) (u : Domain e i) (v : Domain e j) (eqn : f i u = f j v) :
      (M i).readingAt u = (M j).readingAt v := by
    cases i <;> cases j
    exacts [congrArg E.readingAt ((Function.injective_id.prodMap Subtype.val_injective) eqn),
      cross u v eqn, (cross v u eqn.symm).symm,
      congrArg D.readingAt ((Function.injective_id.prodMap hinj) eqn)]
  obtain ⟨G, hG, uniq⟩ :=
    LiftedGerm.existsUnique_sew f (hc.isClosedMap.isQuotientMap hc cover) M same
  exact ⟨G, ⟨hG false, hG true⟩, fun H hH => uniq H
    (fun b => by cases b <;> first | exact hH.1 | exact hH.2)⟩

/-- The pasted exterior movie with its framing and lift (F 358–368). -/
def insert (hinj : Function.Injective e) (h : Matches e E D) : LiftedGerm T (I × Y) :=
  (existsUnique_insert e E D hinj h).exists.choose

theorem insert_restrict (hinj : Function.Injective e) (h : Matches e E D) :
    (insert e E D hinj h).pullback (outside e) = E ∧ (insert e E D hinj h).pullback (input e) = D :=
  (existsUnique_insert e E D hinj h).exists.choose_spec

open Classical in
/-- Stacking two placed movies restricts to the stack in the input and the
stack in the exterior. These two restrictions characterize the substituted
stack by `existsUnique_insert` (F 233–236, 358–368). -/
theorem insert_stack [T2Space V] (hinj : Function.Injective e)
    (outer : Bool → LiftedGerm T (I × exterior e)) (inner : Bool → LiftedGerm T (I × V))
    (h : ∀ i, Matches e (outer i) (inner i)) (hout : MatchTime outer) (hin : MatchTime inner) :
    let G := fun i => insert e (outer i) (inner i) hinj (h i)
    ∃ ht : MatchTime G, (stack G ht).pullback (outside e) = stack outer hout ∧
      (stack G ht).pullback (input e) = stack inner hin :=
  let G := fun i => insert e (outer i) (inner i) hinj (h i)
  have restrict (i) := insert_restrict e (outer i) (inner i) hinj (h i)
  have a (i t) (y : exterior e) : (G i).readingAt (t, y.val) = (outer i).readingAt (t, y) :=
    congrArg (fun H => LiftedGerm.readingAt H (t, y)) (restrict i).1
  have b (i t v) : (G i).readingAt (t, e v) = (inner i).readingAt (t, v) :=
    congrArg (fun H => LiftedGerm.readingAt H (t, v)) (restrict i).2
  have ht : MatchTime G := fun y =>
    if hy : y ∈ exterior e then
      (a false 1 ⟨y, hy⟩).trans ((hout ⟨y, hy⟩).trans (a true 0 ⟨y, hy⟩).symm)
    else
      let ⟨v, hv⟩ := interior_subset (Classical.not_not.mp hy : y ∈ interior (range e))
      hv ▸ (b false 1 v).trans ((hin v).trans (b true 0 v).symm)
  ⟨ht, stack_pullback G ht ⟨Subtype.val, continuous_subtypeVal⟩ outer hout
    (fun i => (restrict i).1), stack_pullback G ht e inner hin (fun i => (restrict i).2)⟩

end ExteriorPlacement

private def middleThird (s : I) : I :=
  ⟨(1 + s) / 3, by constructor <;> linarith [s.property.1, s.property.2]⟩

/-- Transverse coordinate of a product aperture of radius `r` (F 313–324). -/
@[expose] def scaleDisk (r : I) (z : Disk) : Disk :=
  ⟨r.val • z.val, mem_closedBall_zero_iff.mpr (by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.property.1] using
      (mul_le_of_le_one_right r.property.1 (mem_closedBall_zero_iff.mp z.property)).trans
        r.property.2)⟩

/-- Two disjoint parametrized product inputs in the real solid torus, one in
the middle third of each longitudinal slab. At radius strictly below one
both inputs are clear of the outer torus (F 233–236, 358–368, 427–430). -/
def coreInputs (r : I) : C(Bool × (I × Disk), SolidTorus) where
  toFun w := slab w.1 (middleThird w.2.1, scaleDisk r w.2.2)
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun b =>
    (slab b).continuous.comp (by dsimp [middleThird, scaleDisk]; fun_prop)

private theorem middleThird_bounds (s : I) : 0 < (middleThird s : ℝ) ∧ (middleThird s : ℝ) < 1 := by
  dsimp [middleThird]; constructor <;> linarith [s.property.1, s.property.2]

private theorem disjoint_input_slabs (r : I) (u v : I × Disk) :
    coreInputs r (false, u) ≠ coreInputs r (true, v) := fun h =>
  let he := (slab_overlap.mp h).2
  have hb := middleThird_bounds u.1
  he.elim (fun e => hb.2.ne (congrArg Subtype.val e.1))
    (fun e => hb.1.ne' (congrArg Subtype.val e.1))

/-- An input point of either aperture has exactly its specified physical
parametrization. In particular the two inputs cannot collide (F 313–324). -/
theorem coreInputs_injective (r : I) (hr : 0 < (r : ℝ)) : Function.Injective (coreInputs r) :=
  have same (b : Bool) (u v : I × Disk) (he : coreInputs r (b, u) = coreInputs r (b, v)) :
      u = v :=
    have h := slab_injective b he
    have hs : (1 + (u.1 : ℝ)) / 3 = (1 + (v.1 : ℝ)) / 3 := congrArg (fun w => (w.1 : ℝ)) h
    have hz : (r : ℝ) • (u.2 : ℂ) = (r : ℝ) • (v.2 : ℂ) := congrArg (fun w => (w.2 : ℂ)) h
    Prod.ext (Subtype.ext (by linarith)) (Subtype.ext ((smul_right_injective _ hr.ne') hz))
  fun ⟨b, u⟩ ⟨c, v⟩ he => by
    cases b <;> cases c
    exacts [Prod.ext rfl (same false u v he), (disjoint_input_slabs r u v he).elim,
      (disjoint_input_slabs r v u he.symm).elim, Prod.ext rfl (same true u v he)]

/-- These compact parametrized inputs are embedded, and for `r < 1` every
point of the two inputs lies in the interior in the transverse direction
(F 313–324). -/
theorem coreInputs_placement (r : I) (hr : 0 < (r : ℝ)) (hr' : (r : ℝ) < 1) :
    IsClosedEmbedding (coreInputs r) ∧ ∀ u, ‖((coreInputs r u).2 : ℂ)‖ < 1 :=
  ⟨(coreInputs r).continuous.isClosedEmbedding (coreInputs_injective r hr), fun u =>
    show ‖(r : ℝ) • (u.2.2 : ℂ)‖ < 1 from by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.property.1]
      exact (mul_le_of_le_one_right r.property.1
        (mem_closedBall_zero_iff.mp u.2.2.property)).trans_lt hr'⟩

private abbrev Block := I × Disk

/-- Parametrization of one of the two independently labelled inputs inside
the physical movie (F 358–368). -/
def coreInput (r : I) (b : Bool) : C(I × (I × Disk), I × SolidTorus) :=
  (ExteriorPlacement.input (coreInputs r)).comp
    ((ContinuousMap.id I).prodMap ((ContinuousMap.const Block b).prodMk (ContinuousMap.id Block)))

private def tag (b : Bool) : C(I × Block, I × (Bool × Block)) :=
  (ContinuousMap.id I).prodMap ((ContinuousMap.const Block b).prodMk (ContinuousMap.id Block))

private theorem combineInputs {T : ThomModel} (M : Bool → LiftedGerm T (I × Block)) :
    ∃ D : LiftedGerm T (I × (Bool × Block)), ∀ b, D.pullback (tag b) = M b :=
  have hc : Continuous (fun u : Σ _ : Bool, I × Block => tag u.1 u.2) :=
    continuous_sigma fun b => (tag b).continuous
  have cover : Function.Surjective (fun u : Σ _ : Bool, I × Block => tag u.1 u.2) :=
    fun ⟨t, b, u⟩ => ⟨⟨b, t, u⟩, rfl⟩
  (LiftedGerm.existsUnique_sew tag (hc.isClosedMap.isQuotientMap hc cover) M
    (fun b c u v he => by
      obtain rfl : b = c := congrArg (fun w => w.2.1) he
      exact congrArg (M b).readingAt (congrArg (fun w => (w.1, w.2.2)) he))).exists

/-- Place two independent lifted input movies in the two physical sectors of
the designated exterior. The only cross-chart tests are on the retained rims.
The exterior does not have to be one of the inputs (F 233–236, 358–368). -/
theorem place_coreInputs {T : ThomModel} (r : I) (hr : 0 < (r : ℝ))
    (E : LiftedGerm T (I × ExteriorPlacement.exterior (coreInputs r)))
    (M : Bool → LiftedGerm T (I × (I × Disk)))
    (rim : ∀ b t u (h : coreInputs r (b, u) ∈ ExteriorPlacement.exterior (coreInputs r)),
      E.readingAt (t, ⟨coreInputs r (b, u), h⟩) = (M b).readingAt (t, u)) :
    ∃! G : LiftedGerm T (I × SolidTorus),
      G.pullback (ExteriorPlacement.outside (coreInputs r)) = E ∧
        ∀ b, G.pullback (coreInput r b) = M b := by
  obtain ⟨D, hD⟩ := combineInputs M
  have h : ExteriorPlacement.Matches (coreInputs r) E D := fun t ⟨b, u⟩ hu =>
    (rim b t u hu).trans (congrArg (fun H => LiftedGerm.readingAt H (t, u)) (hD b)).symm
  obtain ⟨G, hG, unique⟩ := ExteriorPlacement.existsUnique_insert (coreInputs r) E D
    (coreInputs_injective r hr) h
  have recover (H : LiftedGerm T (I × SolidTorus))
      (hu : ∀ b, H.pullback (coreInput r b) = M b) :
      H.pullback (ExteriorPlacement.input (coreInputs r)) = D := by
    apply LiftedGerm.ext_reading
    rintro ⟨t, b, u⟩
    exact (congrArg (fun K => LiftedGerm.readingAt K (t, u)) (hu b)).trans
      (congrArg (fun K => LiftedGerm.readingAt K (t, u)) (hD b)).symm
  exact ⟨G, ⟨hG.1, fun b => (congrArg (fun K => LiftedGerm.pullback K (tag b)) hG.2).trans (hD b)⟩,
    fun H hh => unique H ⟨hh.1, recover H hh.2⟩⟩

/-- On either parametrized input the four-foot cylinder has the ordered
normal map of its two rescaled feet, with the positive real rescaling
factor `r²` (F 223–236, X 1748–1760). -/
theorem coreInput_frame (r : I) (hr : 0 < (r : ℝ)) (b : Bool) (p q : Disk)
    (w : I × (I × Disk)) :
    Movie.normalComplex ((coreCylinder p q).f (coreInput r b w)) =
      (r.val : ℂ) ^ 2 * pairEquation ((p : ℂ) / r.val) ((q : ℂ) / r.val) w.2.2 := by
  change Movie.normalComplex (Movie.normalComplex.symm (pairEquation p q (r.val • (w.2.2 : ℂ)))) = _
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  simp [pairEquation, Complex.real_smul, field, pow_two]

/-- Reinserting the stationary movies with the lifted cylinder as exterior
recovers that same global cylinder, including its disk-relative path. The
two input lifts are constructed directly from the meridional foot lift
(F 223–236, 358–368, X 1748–1760). -/
theorem reinsert_coreCylinder (p q : Disk) (R : ℝ) (hp : ‖(p : ℂ)‖ < R)
    (hq : ‖(q : ℂ)‖ < R) (hne : p ≠ q) (T : ThomModel) (r : I) (hr : 0 < (r : ℝ)) :
    let C : LiftedGerm T (I × SolidTorus) := ⟨_, coreCylinderLift p q R hp hq hne T⟩
    let z : C(I × (I × Disk), Disk) :=
      ⟨fun w => scaleDisk r w.2.2, by dsimp [scaleDisk]; fun_prop⟩
    let D : LiftedGerm T (I × (I × Disk)) := ⟨_, (footLift p q R hp hq hne T).pullback z⟩
    ∀ H : LiftedGerm T (I × SolidTorus),
      H.pullback (ExteriorPlacement.outside (coreInputs r)) =
        C.pullback (ExteriorPlacement.outside (coreInputs r)) →
      (∀ b, H.pullback (coreInput r b) = D) → H = C := by
  intro C z D H he hi
  apply (place_coreInputs r hr (C.pullback (ExteriorPlacement.outside (coreInputs r)))
    (fun _ => D) (fun _ _ _ _ => rfl)).unique
  exacts [⟨he, hi⟩, ⟨rfl, fun _ => rfl⟩]

/-- Either marked meridian, in the order of the outgoing slab (F 574–576). -/
@[expose] def diskAt (j : Bool) : C(Disk, SolidTorus) :=
  (slab false).comp ((ContinuousMap.const Disk (bank j)).prodMk (ContinuousMap.id Disk))

/-- Both meridians have an open neighbourhood in the retained exterior,
uniformly over both input blocks (F 381–384, 427–435). -/
theorem diskAt_exterior (r : I) (j : Bool) (z : Disk) :
    diskAt j z ∈ interior (ExteriorPlacement.exterior (coreInputs r)) :=
  have miss : diskAt j z ∉ range (coreInputs r) := by
    rintro ⟨⟨b, s, x⟩, he⟩
    have hb := middleThird_bounds s
    cases b
    · have et : middleThird s = bank j := congrArg Prod.fst (slab_injective false he)
      cases j <;> simp [bank] at et <;> simp [et] at hb
    · obtain ⟨_, ⟨_, ht⟩ | ⟨_, ht⟩⟩ := slab_overlap.mp he.symm
      exacts [hb.1.ne' (congrArg Subtype.val ht), hb.2.ne (congrArg Subtype.val ht)]
  interior_maximal (compl_subset_compl.mpr interior_subset)
    (isCompact_range (coreInputs r).continuous).isClosed.isOpen_compl miss

/-- Replacing both input movies inside the apertures preserves the given
global exterior evaluation on each marked disk, including the full lift
(F 223–236, 427–435). -/
theorem same_on_meridian {T : ThomModel} (r : I) (j : Bool)
    {G H : LiftedGerm T (I × SolidTorus)}
    (he : G.pullback (ExteriorPlacement.outside (coreInputs r)) =
      H.pullback (ExteriorPlacement.outside (coreInputs r))) :
    G.pullback ((ContinuousMap.id I).prodMap (diskAt j)) =
      H.pullback ((ContinuousMap.id I).prodMap (diskAt j)) :=
  LiftedGerm.ext_reading fun ⟨t, z⟩ =>
    let y : ExteriorPlacement.exterior (coreInputs r) :=
      ⟨diskAt j z, interior_subset (diskAt_exterior r j z)⟩
    congrArg (fun K => LiftedGerm.readingAt K (t, y)) he

end ExoticS4.Annular.MeridionalCut
