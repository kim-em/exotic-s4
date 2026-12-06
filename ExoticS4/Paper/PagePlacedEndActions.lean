module

public import ExoticS4.Paper.PageVacuumCone
public import ExoticS4.Lib.Gluing.PageEndSlide
public import ExoticS4.Lib.Gluing.SweepAlgebra.Localization
public import ExoticS4.Lib.Algebra.Toolkit
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # End comparisons on ordinary placed page Homs

F 2748–2786, 3163–3169. A single placed Laurent coefficient acts in
the active page slot of a tuple. The other slots may vary at both
ends. Over the ground field, pure tensors span, and local nilpotence on
such generators extends to arbitrary finite sums. Both polynomial
actions in this calculation are the ordinary actions of the marked sewing.
-/

@[expose] public noncomputable section

namespace ExoticS4.DetectionPageSewing

open MvPolynomial
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {ι V : Type} [AddCommGroup V] [Module k V]

private theorem ordinary_const (L : MvPolynomial ι ℚ →+* Module.End k V) (s : ℚ) :
    L (C s) = algebraMap k _ (algebraMap ℚ k s) :=
  DFunLike.congr_fun (RingHom.ext_rat (L.comp C)
    ((algebraMap k (Module.End k V)).comp (algebraMap ℚ k))) s

private theorem commute_poly (L : MvPolynomial ι ℚ →+* Module.End k V) (u : Module.End k V)
    (h : ∀ i, Commute (L (X i)) u) (p : MvPolynomial ι ℚ) : Commute (L p) u :=
  p.induction_on (motive := fun f => Commute (L f) u)
    (fun s => (ordinary_const L s) ▸ Algebra.commutes _ _)
    (fun _ _ hf hg => (map_add L _ _) ▸ hf.add_left hg)
    (fun _ i hf => (map_mul L _ _) ▸ hf.mul_left (h i))

private theorem polynomial_nil (L R : MvPolynomial ι ℚ →+* Module.End k V)
    (hX : ∀ i j, Commute (L (X i)) (R (X j)))
    (h : ∀ i x, ∃ n : ℕ, ((L (X i) - R (X i)) ^ n) x = 0)
    (p : MvPolynomial ι ℚ) : ∀ x, ∃ n : ℕ, ((L p - R p) ^ n) x = 0 :=
  let lr (f g) := commute_poly L (R g)
    (fun i => (commute_poly R (L (X i)) (fun j => (hX i j).symm) g).symm) f
  let ll (f g) := (Commute.all f g).map L
  let rr (f g) := (Commute.all f g).map R
  let ld (f g) := (ll f g).sub_right (lr f g)
  let rd (f g) := (lr g f).symm.sub_right (rr f g)
  let dd (f g) := (ld f g).sub_left (rd f g)
  p.induction_on
    (fun s x => ⟨1, by simp [ordinary_const]⟩)
    (fun f g hf hg x => by
      simpa only [map_add, add_sub_add_comm] using
        locallyNilpotent_add _ _ (dd f g) hf hg x)
    (fun f i hf x =>
      let g : MvPolynomial ι ℚ := X i
      have eq : L (f * g) - R (f * g) =
          L f * (L g - R g) + R g * (L f - R f) := by
        simp only [map_mul, mul_sub, ← (lr f g).eq, (rr g f).eq]
        abel
      eq ▸ locallyNilpotent_add _ _
        (((lr f g).mul_right (ld f f)).mul_left
          (((rd g g).symm).mul_right (dd g f)))
        (SweepAlgebra.locallyNilpotent_mul _ _ (ld f g) (h i))
        (SweepAlgebra.locallyNilpotent_mul _ _ (rd g f) hf) x)

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)


/-- The ordinary difference acts on the whole bigraded tuple Hom. -/
def ordinaryEndDifference (a b : S.Tuple) (p : MvPolynomial (loops.Words × ℤ) ℚ) :
    Module.End k (C.ordinary.Hom (C.tuple a) (C.tuple b)).H :=
  (C.targetFractions a b).ordinaryAction p - (C.sourceFractions a b).ordinaryAction p

private theorem variables_commute (a b : S.Tuple) (i j : loops.Words × ℤ) :
    Commute ((C.targetFractions a b).ordinaryAction (X i))
      ((C.sourceFractions a b).ordinaryAction (X j)) := by
  have hc (u v z) (y x) : C.ordinary.cohomologyCategory.compL u v z y x =
      (C.ordinary.comp u v z).mapH₂ y x := (C.ordinary.comp u v z).cohomologyTensor_tmul y x
  apply LinearMap.ext
  intro x
  simpa only [mul_apply_eq_comp, C.target_X, C.source_X, hc] using
    (C.ordinary.cohomologyCategory.compL_assoc _ _ _ _ (C.ordinaryCoeff a j) x
      (C.ordinaryCoeff b i)).symm

/-- On an actual ordinary tuple Hom, the two families of signed variables
commute across ends by associativity. Only the finitely many variables in
the given polynomial need an end comparison, including when its monomials
mix Laurent orders (F 2763–2769, 3163–3169). -/
theorem ordinaryPolynomial_endComparison (a b : S.Tuple) (p : MvPolynomial (loops.Words × ℤ) ℚ)
    (single : ∀ i ∈ p.vars, ∀ x, ∃ n : ℕ, (C.ordinaryEndDifference a b (X i) ^ n) x = 0) :
    ∀ x, ∃ n : ℕ, (C.ordinaryEndDifference a b p ^ n) x = 0 := by
  obtain ⟨q, hq⟩ := exists_rename_coe_vars_eq p
  let ren := (rename (R := ℚ) (Subtype.val : p.vars → _)).toRingHom
  let L := (C.targetFractions a b).ordinaryAction.comp ren
  let R := (C.sourceFractions a b).ordinaryAction.comp ren
  have hv (i : p.vars) : ren (X i) = X i.val := rename_X _ _
  have allVars (i : p.vars) : ∀ x, ∃ n : ℕ, ((L (X i) - R (X i)) ^ n) x = 0 := by
    simpa only [L, R, RingHom.comp_apply, hv, ordinaryEndDifference] using single i i.property
  have h := polynomial_nil L R
    (fun i j => by simpa only [L, R, RingHom.comp_apply, hv] using C.variables_commute a b i j)
    allVars q
  simpa only [L, R, ren, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, hq, ordinaryEndDifference] using h

/-- The entry whose endomorphism receives the signed reading of this word
(F 2472–2484, X 1991–2004). -/
abbrev pageEntry (a : S.Tuple) (i : Fin 3) :=
  (S.pageMarking.face i).obj ((S.pageMarking.geometry i).link (a.2 i))

/-- Difference on the one active geometric face, before placing the other
three entries (F 2482–2484, 3163–3166). -/
def faceEndDifference (a b : S.Tuple) (w : loops.Words) (n : ℤ) :
    Module.End k ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H :=
  let D := (S.pageMarking.face w.1).C
  (D.comp _ _ _).mapH₂ ((C.reading b w).coeff n) -
    (D.comp _ _ _).mapH₂.flip ((C.reading a w).coeff n)

/-- Compute the face operator from the two signed readings of a fixed based
word on the specified lifted endpoints. On a marked cut it suffices to give
length preservation and internal primitives for the compositions of the
two indicated cycles (F 2712–2717, 2748–2756, 2770–2786). -/
theorem faceEndDifference_of_cut (a b : S.Tuple) (w : loops.Words) (n : ℤ)
    {seam : (S.pageMarking.cut w.1).Seam} {collar : seam.ProductCollar}
    {E : MarkedExcision (S.pageMarking.face w.1) collar}
    (A : E.PageReading ((S.pageMarking.geometry w.1).link (a.2 w.1)))
    (B : E.PageReading ((S.pageMarking.geometry w.1).link (b.2 w.1)))
    (u : (A.hom A).cocycles) (v : (B.hom B).cocycles) (even : (B.hom B).sgn v.val = v.val)
    (hu : A.toFaceH A ((A.hom A).cls u.val u.property) = (C.reading a w).coeff n)
    (hv : B.toFaceH B ((B.hom B).cls v.val v.property) = (C.reading b w).coeff n) :
    let M := E.negative.homModule A.obj.2.1 B.obj.2.1
    let L := E.positive.homModule A.obj.2.2 B.obj.2.2
    let f := A.cutEndDifference B u v
    DGCat.PreservesLengthLinear M L f →
      (∀ m z, (DGCat.barLayer M L m).d z = 0 →
        ∃ (j : ℕ) (p : (DGCat.barLayer M L m).V),
          (DGCat.barLayer M L m).d p = (DGCat.barTopLinear M L f m ^ j) z) →
      ∀ x, ∃ j : ℕ, ((C.faceEndDifference a b w n) ^ j) x = 0 :=
  fun len prim x => by
    simpa only [hu, hv, faceEndDifference] using A.faceEnd_of_cut_primitives B u v even len prim x

omit [CharZero k] in
private theorem scalarId_heq (D : DGCat k) {b c : D.Obj} (h : b = c) (s : k) :
    HEq (s • (D.Hom b b).cls (D.id b) (D.id_closed b))
      (s • (D.Hom c c).cls (D.id c) (D.id_closed c)) :=
  h ▸ HEq.rfl

private theorem identityWord_coeff (a : S.Tuple) (w : loops.Words)
    (hw : KnotBar.pathClass w.2.val = 1) (n : ℤ) :
    let t := C.tuple a
    C.ordinaryCoeff a (w, n) =
      (if n = 0 then (4 : k) else 0) • (C.ordinary.Hom t t).cls (C.ordinary.id t)
        (C.ordinary.id_closed t) := by
  let F := C.place a w.1
  let t := pageEntry a w.1
  have h := (C.sweeps w.1).coeff_one (a.2 w.1) (S.pageMarking.geometry w.1).vacuumColor n
  have hread : (C.reading a w).coeff n = (if n = 0 then (4 : k) else 0) •
      ((S.pageMarking.face w.1).C.Hom t t).cls _ ((S.pageMarking.face w.1).C.id_closed t) := by
    simpa only [reading, hw, map_one, ite_smul, zero_smul] using h
  have hid := (DGCat.cohEndMap F t).map_one
  have mapped : (F.map t t).mapH ((C.reading a w).coeff n) = (if n = 0 then (4 : k) else 0) •
      (C.ordinary.Hom (F.obj t) (F.obj t)).cls _ (C.ordinary.id_closed _) :=
    (congrArg (F.map t t).mapH hread).trans ((map_smul _ _ _).trans (congrArg (_ • ·) hid))
  exact eq_of_heq ((C.ordinaryCoeff_eq a w n).trans ((heq_of_eq mapped).trans
    (scalarId_heq C.ordinary (C.placedObject a w.1) _)))

/-- For a contractible based page loop the signed reading has the same
ordinary action on **every** morphism of every placed tuple, in every
Laurent order. Its constant coefficient acts by four (F 2461–2468,
X 1998–2004). This case uses the geometric identity-word normalization. -/
theorem ordinaryEndDifference_identityWord (a b : S.Tuple) (w : loops.Words)
    (hw : KnotBar.pathClass w.2.val = 1) (n : ℤ) :
    C.ordinaryEndDifference a b (X (w, n)) = 0 := by
  let D := C.ordinary.cohomologyCategory
  let u := C.tuple a
  let v := C.tuple b
  let c := if n = 0 then (4 : k) else 0
  have hleft (x) : (C.ordinary.comp u v v).mapH₂ (c • D.id v) x = c • x :=
    ((C.ordinary.comp u v v).cohomologyTensor_tmul _ _).symm.trans
      (((D.compL u v v).map_smul₂ c (D.id v) x).trans (congrArg (c • ·) (D.id_compL u v x)))
  have hright (x) : (C.ordinary.comp u u v).mapH₂ x (c • D.id u) = c • x :=
    ((C.ordinary.comp u u v).cohomologyTensor_tmul _ _).symm.trans
      (((D.compL u u v x).map_smul c (D.id u)).trans (congrArg (c • ·) (D.compL_id u v x)))
  exact LinearMap.ext fun x => by
    simp only [ordinaryEndDifference, LinearMap.sub_apply, C.target_X, C.source_X,
      C.identityWord_coeff a w hw n, C.identityWord_coeff b w hw n]
    exact (congrArg₂ (· - ·) (hleft x) (hright x)).trans (sub_self _)

/-- On a tensor presentation of an ordinary tuple Hom, it suffices to slide
the one active page reading on its own Hom. Both placement equations concern
pure tuples, and the other entries can change between source and target.
There is no uniform bound on the powers (F 3163–3169). -/
theorem ordinaryVariable_of_face (a b : S.Tuple) (w : loops.Words) (n : ℤ)
    {V : Type} [AddCommGroup V] [Module k V]
    (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H ⊗[k] V
      →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H)
    (covers : Function.Surjective placeHom)
    (target : ∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
      ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
        (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z)))
    (source : ∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
      y ((C.reading a w).coeff n) ⊗ₜ[k] z) =
        (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff a (w, n)))
    (slide : ∀ y, ∃ j : ℕ, ((C.faceEndDifference a b w n) ^ j) y = 0) :
    ∀ x, ∃ j : ℕ, (C.ordinaryEndDifference a b (X (w, n)) ^ j) x = 0 :=
  let f := C.faceEndDifference a b w n
  let g := C.ordinaryEndDifference a b (X (w, n))
  have hs (z : V) : Function.Semiconj (fun y => placeHom (y ⊗ₜ[k] z)) f g := fun y => by
    simp only [f, g, ordinaryEndDifference, faceEndDifference, LinearMap.sub_apply,
      LinearMap.flip_apply,
      TensorProduct.sub_tmul, map_sub, C.target_X, C.source_X, target, source]
  have pure (y) (z : V) : placeHom (y ⊗ₜ[k] z) ∈ g.maxGenEigenspace 0 :=
    let ⟨j, hj⟩ := (slide y : ∃ j : ℕ, (f ^ j) y = 0)
    have eq := (hs z).iterate_right j y
    have kill : (g ^ j) (placeHom (y ⊗ₜ[k] z)) = 0 := calc
      _ = placeHom ((f ^ j) y ⊗ₜ[k] z) := by
        simpa only [← FunLike.coe_pow_eq_iterate] using eq.symm
      _ = 0 := by rw [hj, TensorProduct.zero_tmul, map_zero]
    by simpa using (show ∃ j : ℕ, (g ^ j) (placeHom (y ⊗ₜ[k] z)) = 0 from ⟨j, kill⟩)
  fun x =>
    let ⟨v, hv⟩ := covers x
    have mem : placeHom v ∈ g.maxGenEigenspace 0 :=
      TensorProduct.inductionOn (motive := fun u => placeHom u ∈ g.maxGenEigenspace 0) v pure
        (fun _ _ h h' => (map_add placeHom _ _) ▸ (g.maxGenEigenspace 0).add_mem h h')
    by simpa only [hv, Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] using mem

end ExoticS4.DetectionPageSewing
