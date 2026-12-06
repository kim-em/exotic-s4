module

public import ExoticS4.Paper.PageVerdierFractions

/-! # The images of all joint denominators in the marked page model

F 3151–3164. On every geometric Hom, the prescribed fraction comparison
identifies postcomposition by the image of the ordinary cycle with the
unit action of the same rational denominator.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.InternalTranslate

open CategoryTheory TauCeti

/-- A quasi-isomorphism given by postcomposition on the endomorphism complex
gives an inverse in every internal translate. Project the inverse class to
bidegree zero before representing it by an ordinary cycle (F 3151–3164). -/
theorem homOfZeroCycle_isIso {k : Type} [Field k] {D : DGCat k} {B : D.Obj}
    (z : (D.Hom B B).ZeroCycle) (h : (D.postComp z.val.val z.val.property z.property B).QuasiIso)
    (q : ℤ) : IsIso (homOfZeroCycle z.val.val z.val.property z.property q) := by
  let E := D.Hom B B
  let p := D.postComp z.val.val z.val.property z.property B
  let := cohEndRing D B
  let u := E.cls z.val.val z.val.property
  have action (x : E.H) : p.mapH x = u * x := by
    obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls x
    rw [cohEnd_mul]
    exact ((D.comp B B B).mapH₂_cls z.val.property hy).symm
  obtain ⟨v, hv⟩ := h.surjective (1 : E.H)
  obtain ⟨x, dx, hx, he⟩ := E.exists_cls_of_mem_Hdeg (E.HProj_mem (0, 0) v)
  let w := E.cls x dx
  have huw : u * w = 1 := by
    rw [← action, show w = E.HProj (0, 0) v from he, GComplex.Hom.mapH_HProj, hv]
    change E.HProj (0, 0) (E.cls (D.id B) _) = E.cls (D.id B) _
    rw [GComplex.HProj_cls]
    exact E.cls_congr _ _ (E.proj_of_mem (0, 0) (D.id_deg B))
  have hwu : w * u = 1 := h.injective (by rw [action, action, ← mul_assoc, huw, one_mul, mul_one])
  have inverse {s t : E.V} (hs : E.d s = 0) (ht : E.d t = 0) (ds : s ∈ E.deg 0 0)
      (dt : t ∈ E.deg 0 0) (eqn : E.cls t ht * E.cls s hs = 1) :
      homOfZeroCycle s hs ds q ≫ homOfZeroCycle t ht dt q = 𝟙 _ := by
    apply (homOfZeroCycle_comp s t hs ht ds dt q).trans
    apply Eq.trans _ (homOfZeroCycle_id B q)
    apply homOfZeroCycle_congr
    rw [cohEnd_mul] at eqn
    exact ((D.comp B B B).mapH₂_cls ht hs).symm.trans eqn
  exact ⟨homOfZeroCycle x dx hx q, inverse _ _ _ _ hwu, inverse _ _ _ _ huw⟩

end ExoticS4.DGCat.InternalTranslate

namespace ExoticS4.DetectionPageSewing

open DGCat

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

local notation "D" => S.initialSewing.localized
local notation "Tests" => SweepAlgebra.oneColorDenominators loops.atPin

/-- Map the neutral cycle for the actual polynomial into the geometric
page dg category (F 3151–3156). -/
abbrev imageDenominatorCycle (b : S.Tuple) (d : Tests) :=
  (C.denominatorCycle b d).map (C.loc.map _ _)

private theorem imageDenominatorCycle_class (b : S.Tuple) (d : Tests) :
    let t := C.loc.obj (C.tuple b)
    let E := (D).Hom t t
    let z := C.imageDenominatorCycle b d
    E.cls z.val.val z.val.property =
      C.coefficients b (algebraMap _ _ d.val) (E.cls ((D).id t) ((D).id_closed t)) :=
  let t := C.tuple b
  let E := C.ordinary.Hom t t
  letI := cohEndRing C.ordinary t
  letI := cohEndRing (D) (C.loc.obj t)
  have h₁ : (C.loc.map t t).mapH 1 = 1 := (cohEndMap C.loc t).map_one
  have h := (C.targetFractions b b).commute d.val (1 : E.H)
  (congrArg (C.loc.map t t).mapH (C.denominatorCycle_class b d)).trans
    (h.symm.trans (congrArg ((C.coefficients b) (algebraMap _ _ d.val)) h₁))

/-- The image of the chosen denominator on the specified target tuple acts
invertibly on every localized source Hom. This uses the given target Hom
fraction comparison (F 3151–3164). -/
theorem imageDenominator_postComp_quasiIso (a b : S.Tuple) (d : Tests) :
    let z := C.imageDenominatorCycle b d
    ((D).postComp z.val.val z.val.property z.property (C.loc.obj (C.tuple a))).QuasiIso :=
  let A := C.loc.obj (C.tuple a)
  let B := C.loc.obj (C.tuple b)
  let z := C.imageDenominatorCycle b d
  let p := (D).postComp z.val.val z.val.property z.property A
  have compare (x : ((D).Hom A B).H) :
      p.mapH x = ((C.targetFractions a b).fractionAction (algebraMap _ _ d.val)) x :=
    let ⟨y, hy, ey⟩ := GComplex.exists_cls x
    calc
      p.mapH x = ((D).comp A B B).mapH₂ (((D).Hom B B).cls z.val.val z.val.property) x := by
        exact ey ▸ (((D).comp A B B).mapH₂_cls z.val.property hy).symm
      _ = _ := (congrArg (fun u => ((D).comp A B B).mapH₂ u x)
        (C.imageDenominatorCycle_class b d)).trans (C.target_frac a b _ x).symm
  have heq := LinearMap.ext compare
  show Function.Bijective p.mapH from heq.symm ▸ ((Module.End.isUnit_iff _).mp
    ((IsLocalization.map_units (Localization _) d).map (C.targetFractions a b).fractionAction))

/-- Each translated denominator image in the geometric page has a two-sided
inverse represented by a homogeneous cycle (F 3151–3164). -/
theorem imageDenominator_isIso (b : S.Tuple) (d : Tests) (q : ℤ) :
    let z := C.imageDenominatorCycle b d
    CategoryTheory.IsIso (InternalTranslate.homOfZeroCycle z.val.val z.val.property z.property q) :=
  InternalTranslate.homOfZeroCycle_isIso _ (C.imageDenominator_postComp_quasiIso b b d) q

/-- The cone of each tested geometric Yoneda map is acyclic on the whole
localized page category (F 3151–3164, X 2023–2028). Its object set is
identified with the presentation tuples by the marked sewing. -/
theorem imageDenominator_cone_acyclic (b : S.Tuple) (d : Tests) (A : (D).Obj) :
    let z := C.imageDenominatorCycle b d
    ((RightModule.cone ((D).yonedaArrow z.val.val z.val.property z.property)).obj A).Acyclic :=
  let a := S.initialSewing.presentation A
  have ha : C.loc.obj (C.tuple a) = A := S.initialSewing.presentation.injective (C.loc_obj a)
  ha ▸ GComplex.Hom.acyclic_cone _ (C.imageDenominator_postComp_quasiIso a b d)

end ExoticS4.DetectionPageSewing
